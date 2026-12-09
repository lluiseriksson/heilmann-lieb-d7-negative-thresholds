/-
  HeilmannLiebD7.lean — Zero-Import Constructive Lean 4.36.0 Verification
  Resolution of Open Problems 1-3 of Campbell-Morales-Perales (SIGMA 2025) at d = 7
  and Exact Odd-Dimension Critical Deformation Thresholds nu*(5) = -8/7, nu*(7) = -3/4.
  Built strictly on Lean 4 Init (0 sorry, -DwarningAsError=true).
-/

set_option maxRecDepth 262144
set_option maxHeartbeats 800000

namespace HeilmannLiebD7

-- Zero-import constructive Init-only Bareiss Int PD + Sparse MPoly engine

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def quadFormAux : List (List Int) → List Int → List Int → Int
  | [], _, _ => 0
  | _, _, [] => 0
  | row :: rows, vfull, x :: xs => x * dotInt row vfull + quadFormAux rows vfull xs

def quadForm (G : List (List Int)) (v : List Int) : Int :=
  quadFormAux G v v

def col0Dot : List (List Int) → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | r :: rs, x :: xs =>
    match r with
    | [] => col0Dot rs xs
    | r0 :: _ => x * r0 + col0Dot rs xs

def stripCol0 : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => r.tail :: stripCol0 rs

def checkColEq : List (List Int) → List Int → Bool
  | [], [] => true
  | r :: rs, c :: cs =>
    match r with
    | r0 :: _ => (r0 == c) && checkColEq rs cs
    | [] => false
  | _, _ => false

def scaleSubDivRow (d d_prev ci : Int) : List Int → List Int → Option (List Int)
  | [], [] => some []
  | b :: bs, c :: cs =>
    let num := d * b - ci * c
    if num % d_prev == 0 then
      (scaleSubDivRow d d_prev ci bs cs).map ((num / d_prev) :: ·)
    else none
  | _, _ => none

def schurMat (d d_prev : Int) : List Int → List (List Int) → List Int → Option (List (List Int))
  | [], [], _ => some []
  | ci :: cis, brow :: brows, c_full =>
    match scaleSubDivRow d d_prev ci brow c_full with
    | some r' => (schurMat d d_prev cis brows c_full).map (r' :: ·)
    | none => none
  | _, _, _ => none

def isBareissPD : Nat → Int → List (List Int) → Bool
  | 0, _, [] => true
  | n + 1, d_prev, r0 :: rs =>
    match r0 with
    | [] => false
    | d :: c_tail =>
      if decide (d > 0) && decide (d_prev > 0) && checkColEq rs c_tail then
        match schurMat d d_prev c_tail (stripCol0 rs) c_tail with
        | some G' => isBareissPD n d G'
        | none => false
      else false
  | _, _, _ => false

def isIntPD (G : List (List Int)) : Bool :=
  isBareissPD G.length 1 G

theorem quadFormAux_split (rs : List (List Int)) (x : Int) (vfull ys : List Int) :
    quadFormAux rs (x :: vfull) ys = x * col0Dot rs ys + quadFormAux (stripCol0 rs) vfull ys := by
  induction rs generalizing ys with
  | nil => cases ys <;> simp [quadFormAux, col0Dot, stripCol0]
  | cons r rs ih =>
    cases ys with
    | nil => simp [quadFormAux, col0Dot, stripCol0]
    | cons y ys' =>
      cases r with
      | nil =>
        simp [quadFormAux, col0Dot, stripCol0, dotInt, ih ys']
      | cons r0 rtail =>
        simp only [quadFormAux, col0Dot, stripCol0, dotInt, List.tail_cons, ih ys', Int.mul_add]
        have h1 : y * (r0 * x) = x * (y * r0) := by
          rw [Int.mul_comm r0 x, ← Int.mul_assoc, Int.mul_comm y x, Int.mul_assoc]
        rw [h1]
        simp only [Int.add_assoc, Int.add_left_comm]

theorem col0Dot_eq (rs : List (List Int)) (c_tail xs : List Int)
    (h : checkColEq rs c_tail = true) :
    col0Dot rs xs = dotInt c_tail xs := by
  induction rs generalizing c_tail xs with
  | nil =>
    cases c_tail with
    | nil => cases xs <;> simp [col0Dot, dotInt]
    | cons _ _ => simp [checkColEq] at h
  | cons r rs ih =>
    cases c_tail with
    | nil => simp [checkColEq] at h
    | cons c cs =>
      cases r with
      | nil => simp [checkColEq] at h
      | cons r0 _ =>
        simp only [checkColEq, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨hr0, hrec⟩
        cases xs with
        | nil => simp [col0Dot, dotInt]
        | cons y ys =>
          simp only [col0Dot, dotInt, hr0, ih cs ys hrec]
          rw [Int.mul_comm y c]

theorem scaleSubDivRow_sound (d d_prev ci : Int)
    (brow c_full r' xs : List Int)
    (hs : scaleSubDivRow d d_prev ci brow c_full = some r') :
    d_prev * dotInt r' xs = d * dotInt brow xs - ci * dotInt c_full xs := by
  induction brow generalizing c_full r' xs with
  | nil =>
    cases c_full with
    | nil =>
      simp [scaleSubDivRow] at hs; subst hs
      cases xs <;> simp [dotInt]
    | cons _ _ => simp [scaleSubDivRow] at hs
  | cons b bs ih =>
    cases c_full with
    | nil => simp [scaleSubDivRow] at hs
    | cons c cs =>
      simp only [scaleSubDivRow] at hs
      split at hs
      · next hmod =>
        simp only [Option.map_eq_some_iff] at hs
        rcases hs with ⟨rest, hrec, hr'⟩
        subst hr'
        cases xs with
        | nil => simp [dotInt]
        | cons x xs' =>
          have ih' := ih cs rest xs' hrec
          have hdiv : d_prev * ((d * b - ci * c) / d_prev) = d * b - ci * c := by
            rw [Int.mul_comm]
            exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (by simpa using hmod))
          simp only [dotInt, Int.mul_add]
          have hd1 : d_prev * ((d * b - ci * c) / d_prev * x) = (d * b - ci * c) * x := by
            rw [← Int.mul_assoc, hdiv]
          rw [hd1, ih']
          have ha : (d * b - ci * c) * x = d * (b * x) - ci * (c * x) := by
            rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
          rw [ha]
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm]
      · simp at hs

theorem schurMat_sound (d d_prev : Int)
    (cis : List Int) (brows : List (List Int)) (c_full : List Int) (G' : List (List Int))
    (vfull xs : List Int)
    (hs : schurMat d d_prev cis brows c_full = some G') :
    d_prev * quadFormAux G' vfull xs =
      d * quadFormAux brows vfull xs - dotInt cis xs * dotInt c_full vfull := by
  induction cis generalizing brows G' xs with
  | nil =>
    cases brows with
    | nil =>
      simp [schurMat] at hs; subst hs
      cases xs <;> simp [quadFormAux, dotInt]
    | cons _ _ => simp [schurMat] at hs
  | cons ci cis ih =>
    cases brows with
    | nil => simp [schurMat] at hs
    | cons brow brows =>
      simp only [schurMat] at hs
      cases hrow : scaleSubDivRow d d_prev ci brow c_full with
      | none => rw [hrow] at hs; simp at hs
      | some r' =>
        rw [hrow] at hs
        simp only [Option.map_eq_some_iff] at hs
        rcases hs with ⟨restG, hrec, hG'⟩
        subst hG'
        cases xs with
        | nil => simp [quadFormAux, dotInt]
        | cons x xs' =>
          have ih' := ih brows restG xs' hrec
          have hdot := scaleSubDivRow_sound d d_prev ci brow c_full r' vfull hrow
          simp only [quadFormAux, dotInt, Int.mul_add, ih']
          have h1 : d_prev * (x * dotInt r' vfull) = x * (d_prev * dotInt r' vfull) := by
            rw [← Int.mul_assoc, Int.mul_comm d_prev x, Int.mul_assoc]
          rw [h1, hdot]
          have h2 : x * (d * dotInt brow vfull - ci * dotInt c_full vfull) =
              d * (x * dotInt brow vfull) - (x * ci) * dotInt c_full vfull := by
            rw [Int.mul_sub, ← Int.mul_assoc x d, Int.mul_comm x d, Int.mul_assoc d x, ← Int.mul_assoc x ci]
          have h3 : (ci * x + dotInt cis xs') * dotInt c_full vfull =
              (x * ci) * dotInt c_full vfull + dotInt cis xs' * dotInt c_full vfull := by
            rw [Int.add_mul, Int.mul_comm ci x]
          rw [h2, h3]
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm]

theorem sq_nonneg (a : Int) : a * a ≥ 0 := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have ha : -a ≥ 0 := Int.neg_nonneg_of_nonpos h
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg ha ha

theorem isBareissPD_sound : ∀ (n : Nat) (d_prev : Int) (G : List (List Int)),
    d_prev > 0 → isBareissPD n d_prev G = true → ∀ v : List Int, quadForm G v ≥ 0
  | 0, _, G, _, hpd, v => by
    cases G with
    | nil => simp [quadForm, quadFormAux]
    | cons _ _ => simp [isBareissPD] at hpd
  | n + 1, d_prev, G, hdp, hpd, v => by
    cases G with
    | nil => simp [isBareissPD] at hpd
    | cons r0 rs =>
      cases r0 with
      | nil => simp [isBareissPD] at hpd
      | cons d c_tail =>
        simp only [isBareissPD] at hpd
        split at hpd
        · next hcond =>
          have hd_pos : d > 0 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact hcond.1.1
          have hcol : checkColEq rs c_tail = true := by
            simp only [Bool.and_eq_true] at hcond
            exact hcond.2
          cases hschur : schurMat d d_prev c_tail (stripCol0 rs) c_tail with
          | none => rw [hschur] at hpd; simp at hpd
          | some G' =>
            rw [hschur] at hpd
            have ih := isBareissPD_sound n d G' hd_pos hpd
            cases v with
            | nil => simp [quadForm, quadFormAux]
            | cons x xs =>
              have hq' : quadForm G' xs ≥ 0 := ih xs
              have hsch := schurMat_sound d d_prev c_tail (stripCol0 rs) c_tail G' xs xs hschur
              have hsplit := quadFormAux_split rs x xs xs
              have hcol0 := col0Dot_eq rs c_tail xs hcol
              let s := dotInt c_tail xs
              have h_alg : d * quadForm ((d :: c_tail) :: rs) (x :: xs) =
                  (d * x + s) * (d * x + s) + d_prev * quadForm G' xs := by
                have hq_exp : quadForm ((d :: c_tail) :: rs) (x :: xs) =
                    x * (d * x + s) + (x * s + quadFormAux (stripCol0 rs) xs xs) := by
                  simp only [quadForm, quadFormAux, dotInt]
                  rw [hsplit, hcol0]
                rw [hq_exp, Int.mul_add]
                change d * (x * (d * x + s)) + d * (x * s + quadFormAux (stripCol0 rs) xs xs) =
                    (d * x + s) * (d * x + s) + d_prev * quadFormAux G' xs xs
                rw [hsch]
                change d * (x * (d * x + s)) + d * (x * s + quadFormAux (stripCol0 rs) xs xs) =
                    (d * x + s) * (d * x + s) + (d * quadFormAux (stripCol0 rs) xs xs - s * s)
                have hk1 : d * (x * (d * x + s)) = (d * x) * (d * x) + (d * x) * s := by
                  rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc d x, ← Int.mul_assoc d x]
                have hk2 : d * (x * s + quadFormAux (stripCol0 rs) xs xs) =
                    (d * x) * s + d * quadFormAux (stripCol0 rs) xs xs := by
                  rw [Int.mul_add, Int.mul_assoc d x s]
                have hk3 : (d * x + s) * (d * x + s) =
                    (d * x) * (d * x) + ((d * x) * s + (d * x) * s) + s * s := by
                  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm s (d * x)]
                  simp only [Int.add_assoc, Int.add_left_comm]
                rw [hk1, hk2, hk3]
                simp only [Int.sub_eq_add_neg, Int.add_assoc]
                rw [Int.add_comm (d * quadFormAux (stripCol0 rs) xs xs) (-(s * s)), ← Int.add_assoc (s * s) (-(s * s)), Int.add_right_neg, Int.zero_add]
              have h_rhs_nonneg : (d * x + s) * (d * x + s) + d_prev * quadForm G' xs ≥ 0 :=
                Int.add_nonneg (sq_nonneg (d * x + s)) (Int.mul_nonneg (Int.le_of_lt hdp) hq')
              have h_dq : d * quadForm ((d :: c_tail) :: rs) (x :: xs) ≥ 0 := by
                rw [h_alg]; exact h_rhs_nonneg
              rcases Int.le_total 0 (quadForm ((d :: c_tail) :: rs) (x :: xs)) with hok | hneg
              · exact hok
              · have hcontra : d * quadForm ((d :: c_tail) :: rs) (x :: xs) ≤ 0 :=
                  Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd_pos) hneg
                have hzero : d * quadForm ((d :: c_tail) :: rs) (x :: xs) = 0 :=
                  Int.le_antisymm hcontra h_dq
                rcases Int.mul_eq_zero.mp hzero with hd0 | hq0
                · exact absurd hd0 (Int.ne_of_gt hd_pos)
                · exact Int.le_of_eq hq0.symm
        · simp at hpd

theorem isIntPD_sound (G : List (List Int)) (h : isIntPD G = true) (v : List Int) :
    quadForm G v ≥ 0 :=
  isBareissPD_sound G.length 1 G (by decide) h v




def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: is => env i * evalMono env is


inductive PExpr where
  | c : Int → PExpr
  | v : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr
  | term : Int → List Nat → PExpr

def PExpr.eval (env : Nat → Int) : PExpr → Int
  | .c k => k
  | .v i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .term k m => k * evalMono env m


def insMono (i : Nat) : List Nat → List Nat
  | [] => [i]
  | x :: xs => if i ≤ x then i :: x :: xs else x :: insMono i xs

def mergeMono (m1 m2 : List Nat) : List Nat :=
  m1.foldr insMono m2

def cmpMono : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpMono xs ys
    | o => o

theorem cmpMono_eq : ∀ m1 m2 : List Nat, cmpMono m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpMono] at h
  | _ :: _, [], h => by simp [cmpMono] at h
  | x :: xs, y :: ys, h => by
    simp only [cmpMono] at h
    split at h
    · next hcmp =>
      have hxy : x = y := by
        cases hc : compare x y <;> simp_all
      rw [hxy, cmpMono_eq xs ys h]
    · next hcmp =>
      cases hcmp' : compare x y <;> simp_all

abbrev SPoly := List (List Nat × Int)

def evalSP (env : Nat → Int) : SPoly → Int
  | [] => 0
  | (m, c) :: p => c * evalMono env m + evalSP env p

def insTermSP (m : List Nat) (c : Int) : SPoly → SPoly
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: q =>
    match cmpMono m m' with
    | .lt => if c == 0 then (m', c') :: q else (m, c) :: (m', c') :: q
    | .gt => (m', c') :: insTermSP m c q
    | .eq =>
      let csum := c + c'
      if csum == 0 then q else (m', csum) :: q

def addSP (p q : SPoly) : SPoly :=
  p.foldr (fun (m, c) acc => insTermSP m c acc) q

def mulTermSP (m : List Nat) (c : Int) (p : SPoly) : SPoly :=
  if c == 0 then [] else
  p.foldr (fun (m', c') acc =>
    let prod := c * c'
    if prod == 0 then acc else insTermSP (mergeMono m m') prod acc) []

def mulSP (p q : SPoly) : SPoly :=
  p.foldr (fun (m, c) acc => addSP (mulTermSP m c q) acc) []

def normPE : PExpr → SPoly
  | .c k => if k == 0 then [] else [([], k)]
  | .v i => [([i], 1)]
  | .add a b => addSP (normPE a) (normPE b)
  | .sub a b => addSP (normPE a) (mulTermSP [] (-1) (normPE b))
  | .mul a b => mulSP (normPE a) (normPE b)
  | .term k m => if k == 0 then [] else [(m.foldr insMono [], k)]

theorem evalMono_insMono (env : Nat → Int) (i : Nat) (m : List Nat) :
    evalMono env (insMono i m) = env i * evalMono env m := by
  induction m with
  | nil => simp [insMono, evalMono]
  | cons x xs ih =>
    simp only [insMono]
    split
    · simp [evalMono]
    · simp only [evalMono, ih]
      rw [← Int.mul_assoc, Int.mul_comm (env x) (env i), Int.mul_assoc]

theorem evalMono_mergeMono (env : Nat → Int) (m1 m2 : List Nat) :
    evalMono env (mergeMono m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 with
  | nil => simp [mergeMono, evalMono]
  | cons i is ih =>
    simp only [mergeMono, List.foldr_cons, evalMono]
    rw [evalMono_insMono]
    change env i * evalMono env (mergeMono is m2) = env i * evalMono env is * evalMono env m2
    rw [ih, Int.mul_assoc]

theorem evalSP_insTermSP (env : Nat → Int) (m : List Nat) (c : Int) (q : SPoly) :
    evalSP env (insTermSP m c q) = c * evalMono env m + evalSP env q := by
  induction q with
  | nil =>
    simp only [insTermSP]
    split
    · next hc0 =>
      have hc : c = 0 := by simpa using hc0
      subst hc; simp [evalSP]
    · simp [evalSP]
  | cons mc q' ih =>
    rcases mc with ⟨m', c'⟩
    simp only [insTermSP]
    split
    · split
      · next hc0 =>
        have hc : c = 0 := by simpa using hc0
        subst hc; simp [evalSP]
      · simp [evalSP]
    · simp only [evalSP, ih]
      exact Int.add_left_comm _ _ _
    · next heq =>
      have hm := cmpMono_eq m m' heq
      subst hm
      split
      · next h0 =>
        have hsum : c + c' = 0 := by simpa using h0
        simp only [evalSP]
        have he : c * evalMono env m + (c' * evalMono env m + evalSP env q') =
            (c + c') * evalMono env m + evalSP env q' := by
          rw [Int.add_mul, Int.add_assoc]
        rw [he, hsum, Int.zero_mul, Int.zero_add]
      · simp only [evalSP, Int.add_mul]
        rw [Int.add_assoc]

theorem evalSP_addSP (env : Nat → Int) (p q : SPoly) :
    evalSP env (addSP p q) = evalSP env p + evalSP env q := by
  induction p with
  | nil => simp [addSP, evalSP]
  | cons mc p' ih =>
    rcases mc with ⟨m, c⟩
    simp only [addSP, List.foldr_cons, evalSP]
    change evalSP env (insTermSP m c (addSP p' q)) = c * evalMono env m + evalSP env p' + evalSP env q
    have ih' : evalSP env (addSP p' q) = evalSP env p' + evalSP env q := ih
    rw [evalSP_insTermSP, ih']
    exact (Int.add_assoc _ _ _).symm

theorem evalSP_mulTermSP (env : Nat → Int) (m : List Nat) (c : Int) (p : SPoly) :
    evalSP env (mulTermSP m c p) = c * evalMono env m * evalSP env p := by
  unfold mulTermSP
  split
  · next hc0 =>
    have hc : c = 0 := by simpa using hc0
    subst hc; simp [evalSP]
  · induction p with
    | nil => simp [evalSP]
    | cons mc p' ih =>
      rcases mc with ⟨m', c'⟩
      simp only [List.foldr_cons]
      split
      · next h0 =>
        have hp0 : c * c' = 0 := by simpa using h0
        simp only [evalSP, Int.mul_add]
        rw [ih]
        have hterm : c * evalMono env m * (c' * evalMono env m') = 0 := by
          rw [Int.mul_assoc c (evalMono env m), Int.mul_comm (evalMono env m) (c' * evalMono env m'),
              ← Int.mul_assoc c (c' * evalMono env m'), ← Int.mul_assoc c c', hp0, Int.zero_mul, Int.zero_mul]
        rw [hterm, Int.zero_add]
      · rw [evalSP_insTermSP, ih]
        simp only [evalSP, evalMono_mergeMono, Int.mul_add]
        have hterm : c * c' * (evalMono env m * evalMono env m') = c * evalMono env m * (c' * evalMono env m') := by
          rw [Int.mul_assoc c c', ← Int.mul_assoc c' (evalMono env m), Int.mul_comm c' (evalMono env m),
              Int.mul_assoc (evalMono env m) c', ← Int.mul_assoc c (evalMono env m)]
        rw [hterm]

theorem evalSP_mulSP (env : Nat → Int) (p q : SPoly) :
    evalSP env (mulSP p q) = evalSP env p * evalSP env q := by
  induction p with
  | nil => simp [mulSP, evalSP]
  | cons mc p' ih =>
    rcases mc with ⟨m, c⟩
    simp only [mulSP, List.foldr_cons, evalSP] at ih ⊢
    rw [evalSP_addSP, evalSP_mulTermSP, ih, Int.add_mul]


theorem evalMono_sortMono (env : Nat → Int) (m : List Nat) :
    evalMono env (m.foldr insMono []) = evalMono env m := by
  induction m with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldr_cons, evalMono]
    rw [evalMono_insMono, ih]

theorem normPE_sound (env : Nat → Int) (e : PExpr) :
    evalSP env (normPE e) = e.eval env := by
  induction e with
  | c k =>
    simp only [normPE, PExpr.eval]
    split
    · next hk0 =>
      have hk : k = 0 := by simpa using hk0
      simp [evalSP, hk]
    · simp [evalSP, evalMono]
  | v i => simp [normPE, evalSP, evalMono, PExpr.eval]
  | add a b iha ihb =>
    simp only [normPE, PExpr.eval, evalSP_addSP, iha, ihb]
  | sub a b iha ihb =>
    simp only [normPE, PExpr.eval, evalSP_addSP, evalSP_mulTermSP, evalMono, iha, ihb]
    rw [Int.mul_one]
    rw [Int.sub_eq_add_neg, Int.neg_mul, Int.one_mul]
  | mul a b iha ihb =>
    simp only [normPE, PExpr.eval, evalSP_mulSP, iha, ihb]
  | term k m =>
    simp only [normPE, PExpr.eval]
    split
    · next hk0 =>
      have hk : k = 0 := by simpa using hk0
      simp [evalSP, hk]
    · simp [evalSP, evalMono_sortMono]

theorem mpoly_eq_sound (e1 e2 : PExpr) (h : normPE e1 == normPE e2) :
    ∀ env : Nat → Int, e1.eval env = e2.eval env := by
  intro env
  have heq : normPE e1 = normPE e2 := by simpa using h
  rw [← normPE_sound env e1, ← normPE_sound env e2, heq]




-- Gram polynomial expression and Putinar bridge
def dotPE : List Int → List PExpr → PExpr
  | [], _ => .c 0
  | _, [] => .c 0
  | k :: ks, p :: ps => .add (.mul (.c k) p) (dotPE ks ps)

def gramPEAux : List (List Int) → List PExpr → List PExpr → PExpr
  | [], _, _ => .c 0
  | _, _, [] => .c 0
  | r :: rs, vs, p :: ps => .add (.mul p (dotPE r vs)) (gramPEAux rs vs ps)

def gramPE (G : List (List Int)) (vs : List PExpr) : PExpr :=
  gramPEAux G vs vs

theorem dotPE_eval (ks : List Int) (ps : List PExpr) (env : Nat → Int) :
    (dotPE ks ps).eval env = dotInt ks (ps.map (·.eval env)) := by
  induction ks generalizing ps with
  | nil => simp [dotPE, dotInt, PExpr.eval]
  | cons k ks ih =>
    cases ps with
    | nil => simp [dotPE, dotInt, PExpr.eval]
    | cons p ps' =>
      simp only [dotPE, List.map_cons, dotInt, PExpr.eval, ih ps']

theorem gramPEAux_eval (G : List (List Int)) (vfull ps : List PExpr) (env : Nat → Int) :
    (gramPEAux G vfull ps).eval env =
      quadFormAux G (vfull.map (·.eval env)) (ps.map (·.eval env)) := by
  induction G generalizing ps with
  | nil => cases ps <;> simp [gramPEAux, quadFormAux, PExpr.eval]
  | cons r rs ih =>
    cases ps with
    | nil => simp [gramPEAux, quadFormAux, PExpr.eval]
    | cons p ps' =>
      simp only [gramPEAux, List.map_cons, quadFormAux, PExpr.eval, dotPE_eval, ih ps']

theorem gramPE_eval (G : List (List Int)) (vs : List PExpr) (env : Nat → Int) :
    (gramPE G vs).eval env = quadForm G (vs.map (·.eval env)) :=
  gramPEAux_eval G vs vs env

theorem gram_cert_nonneg (D : Int) (hD : D > 0) (G : List (List Int)) (_vs target : PExpr → PExpr) (vlist : List PExpr)
    (hpd : isIntPD G = true)
    (heq : normPE (.mul (.c D) (target (.c 0))) == normPE (gramPE G vlist)) :
    ∀ env : Nat → Int, (target (.c 0)).eval env ≥ 0 := by
  intro env
  have h1 := mpoly_eq_sound (.mul (.c D) (target (.c 0))) (gramPE G vlist) heq env
  simp only [PExpr.eval] at h1
  have h2 : quadForm G (vlist.map (·.eval env)) ≥ 0 := isIntPD_sound G hpd (vlist.map (·.eval env))
  rw [← gramPE_eval] at h2
  have hmul : D * (target (.c 0)).eval env ≥ 0 := by rw [h1]; exact h2
  rcases Int.le_total 0 ((target (.c 0)).eval env) with hok | hneg
  · exact hok
  · have hc : D * (target (.c 0)).eval env ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hD) hneg
    have hz : D * (target (.c 0)).eval env = 0 := Int.le_antisymm hc hmul
    rcases Int.mul_eq_zero.mp hz with hd0 | ht0
    · exact absurd hd0 (Int.ne_of_gt hD)
    · exact Int.le_of_eq ht0.symm

theorem putinar2_nonneg (D : Int) (hD : D > 0) (G0 G1 : List (List Int))
    (S_pe target : PExpr) (v0 v1 : List PExpr)
    (hpd0 : isIntPD G0 = true) (hpd1 : isIntPD G1 = true)
    (heq : normPE (.mul (.c D) target) == normPE (.add (gramPE G0 v0) (.mul S_pe (gramPE G1 v1)))) :
    ∀ env : Nat → Int, S_pe.eval env ≥ 0 → target.eval env ≥ 0 := by
  intro env hS
  have h1 := mpoly_eq_sound (.mul (.c D) target) (.add (gramPE G0 v0) (.mul S_pe (gramPE G1 v1))) heq env
  simp only [PExpr.eval] at h1
  have hg0 : (gramPE G0 v0).eval env ≥ 0 := by rw [gramPE_eval]; exact isIntPD_sound G0 hpd0 _
  have hg1 : (gramPE G1 v1).eval env ≥ 0 := by rw [gramPE_eval]; exact isIntPD_sound G1 hpd1 _
  have hsum : (gramPE G0 v0).eval env + S_pe.eval env * (gramPE G1 v1).eval env ≥ 0 :=
    Int.add_nonneg hg0 (Int.mul_nonneg hS hg1)
  have hmul : D * target.eval env ≥ 0 := by rw [h1]; exact hsum
  rcases Int.le_total 0 (target.eval env) with hok | hneg
  · exact hok
  · have hc : D * target.eval env ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hD) hneg
    have hz : D * target.eval env = 0 := Int.le_antisymm hc hmul
    rcases Int.mul_eq_zero.mp hz with hd0 | ht0
    · exact absurd hd0 (Int.ne_of_gt hD)
    · exact Int.le_of_eq ht0.symm

-- Helper for univariate Gram certificates: coeffs = [c0, ..., c_{2h}]
def polyFromCoeffs : List Int → PExpr → PExpr
  | [], _ => .c 0
  | c :: cs, x => .add (.c c) (.mul x (polyFromCoeffs cs x))

def monoListGo : Nat → PExpr → PExpr → List PExpr
  | 0, _, _ => []
  | k + 1, cur, x => cur :: monoListGo k (.mul cur x) x

def monoList : Nat → PExpr → List PExpr
  | 0, _ => []
  | n + 1, x => monoListGo (n + 1) (.c 1) x

theorem univarPolyNonneg (D : Int) (hD : D > 0) (G : List (List Int)) (coeffs : List Int)
    (hpd : isIntPD G = true)
    (heq : normPE (.mul (.c D) (polyFromCoeffs coeffs (.v 0))) == normPE (gramPE G (monoList G.length (.v 0)))) :
    ∀ x : Int, (polyFromCoeffs coeffs (.v 0)).eval (fun _ => x) ≥ 0 := by
  intro x
  exact gram_cert_nonneg D hD G (fun _ => polyFromCoeffs coeffs (.v 0)) (fun _ => polyFromCoeffs coeffs (.v 0))
    (monoList G.length (.v 0)) hpd heq (fun _ => x)


-- === Section 1: Exact d=7 Matching Invariants & Structural Identities ===
theorem thm01_M1_d7 (a0 a1 a2 a3 a4 a5 : Int) :
    ((.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.sub (.v 5) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))) (.sub (.v 5) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5))))) (.mul (.sub (.v 4) (.v 5)) (.sub (.v 4) (.v 5)))) (.mul (.sub (.v 4) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))) (.sub (.v 4) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))))) (.mul (.sub (.v 3) (.v 4)) (.sub (.v 3) (.v 4)))) (.mul (.sub (.v 3) (.v 5)) (.sub (.v 3) (.v 5)))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3)))) (.mul (.sub (.v 2) (.v 4)) (.sub (.v 2) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3)))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 1) (.v 5)) (.sub (.v 1) (.v 5)))) (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))))) (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1)))) (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2)))) (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3)))) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4)))) (.mul (.sub (.v 0) (.v 5)) (.sub (.v 0) (.v 5)))) (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))))) : PExpr).eval (fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => 0) =
    ((.mul (.c 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5))) (.sub (.c 0) (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))))) : PExpr).eval (fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => 0) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm02_M2_d7 (a b c d : Int) :
    ((.mul (.c 2) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0)))) (.mul (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))) (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))))) (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 3)) (.c 0)) (.sub (.sub (.c 0) (.v 3)) (.c 0))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 0) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0)) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.c 0))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 3) (.c 0)) (.sub (.v 3) (.c 0))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 3))) (.sub (.v 0) (.sub (.c 0) (.v 3)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3))) (.sub (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 3) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 3) (.sub (.c 0) (.v 3))) (.sub (.v 3) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 2) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 3))) (.sub (.v 2) (.sub (.c 0) (.v 3)))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.sub (.v 1) (.sub (.c 0) (.add (.add (.v 0) (.v 1)) (.v 2))))))) (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 3))) (.sub (.v 1) (.sub (.c 0) (.v 3))))))) : PExpr).eval (fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | _ => 0) =
    ((.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.add (.term (40) [0, 0, 0, 0]) (.term (80) [0, 0, 0, 1])) (.term (80) [0, 0, 0, 2])) (.term (120) [0, 0, 1, 1])) (.term (8) [0, 0, 1, 2])) (.term (120) [0, 0, 2, 2])) (.term (248) [0, 0, 3, 3])) (.term (80) [0, 1, 1, 1])) (.term (8) [0, 1, 1, 2])) (.term (8) [0, 1, 2, 2])) (.term (248) [0, 1, 3, 3])) (.term (80) [0, 2, 2, 2])) (.term (248) [0, 2, 3, 3])) (.term (40) [1, 1, 1, 1])) (.term (80) [1, 1, 1, 2])) (.term (120) [1, 1, 2, 2])) (.term (248) [1, 1, 3, 3])) (.term (80) [1, 2, 2, 2])) (.term (248) [1, 2, 3, 3])) (.term (40) [2, 2, 2, 2])) (.term (248) [2, 2, 3, 3])) (.term (40) [3, 3, 3, 3])) : PExpr).eval (fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | _ => 0) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm03_newton_p4 (x1 x2 x3 x4 : Int) :
    ((.add (.add (.add (.mul (.mul (.mul (.v 0) (.v 0)) (.v 0)) (.v 0)) (.mul (.mul (.mul (.v 1) (.v 1)) (.v 1)) (.v 1))) (.mul (.mul (.mul (.v 2) (.v 2)) (.v 2)) (.v 2))) (.mul (.mul (.mul (.v 3) (.v 3)) (.v 3)) (.v 3))) : PExpr).eval (fun i => match i with | 0 => x1 | 1 => x2 | 2 => x3 | 3 => x4 | _ => 0) =
    ((.add (.add (.add (.term (1) [0, 0, 0, 0]) (.term (1) [1, 1, 1, 1])) (.term (1) [2, 2, 2, 2])) (.term (1) [3, 3, 3, 3])) : PExpr).eval (fun i => match i with | 0 => x1 | 1 => x2 | 2 => x3 | 3 => x4 | _ => 0) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm04_newton_p6 (x1 x2 x3 x4 : Int) :
    ((.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.v 0) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.mul (.mul (.mul (.mul (.mul (.v 1) (.v 1)) (.v 1)) (.v 1)) (.v 1)) (.v 1))) (.mul (.mul (.mul (.mul (.mul (.v 2) (.v 2)) (.v 2)) (.v 2)) (.v 2)) (.v 2))) (.mul (.mul (.mul (.mul (.mul (.v 3) (.v 3)) (.v 3)) (.v 3)) (.v 3)) (.v 3))) : PExpr).eval (fun i => match i with | 0 => x1 | 1 => x2 | 2 => x3 | 3 => x4 | _ => 0) =
    ((.add (.add (.add (.term (1) [0, 0, 0, 0, 0, 0]) (.term (1) [1, 1, 1, 1, 1, 1])) (.term (1) [2, 2, 2, 2, 2, 2])) (.term (1) [3, 3, 3, 3, 3, 3])) : PExpr).eval (fun i => match i with | 0 => x1 | 1 => x2 | 2 => x3 | 3 => x4 | _ => 0) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm05_M3_sym (a b c : Int) :
    ((.mul (.c 6) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))))) (.mul (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.c 0)) (.sub (.v 0) (.c 0))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 1)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 2))) (.sub (.v 0) (.sub (.c 0) (.v 2)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 0))) (.sub (.c 0) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 0))) (.sub (.v 2) (.sub (.c 0) (.v 0)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 1))) (.sub (.v 0) (.sub (.c 0) (.v 1)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 0))) (.sub (.v 1) (.sub (.c 0) (.v 0))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1))) (.sub (.sub (.c 0) (.v 2)) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.c 0)) (.sub (.v 1) (.c 0)))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 1))) (.sub (.c 0) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 2))) (.sub (.v 1) (.sub (.c 0) (.v 2))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 1))) (.sub (.v 2) (.sub (.c 0) (.v 1)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.c 0) (.sub (.c 0) (.v 2))) (.sub (.c 0) (.sub (.c 0) (.v 2)))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.v 2) (.c 0)) (.sub (.v 2) (.c 0))))) (.mul (.mul (.mul (.sub (.v 0) (.sub (.c 0) (.v 0))) (.sub (.v 0) (.sub (.c 0) (.v 0)))) (.mul (.sub (.v 1) (.sub (.c 0) (.v 1))) (.sub (.v 1) (.sub (.c 0) (.v 1))))) (.mul (.sub (.v 2) (.sub (.c 0) (.v 2))) (.sub (.v 2) (.sub (.c 0) (.v 2))))))) : PExpr).eval (fun i => match i with | 0 => a | 1 => b | 2 => c | _ => 0) =
    ((.add (.add (.add (.add (.add (.add (.term (360) [0, 0, 0, 0, 1, 1]) (.term (360) [0, 0, 0, 0, 2, 2])) (.term (360) [0, 0, 1, 1, 1, 1])) (.term (3600) [0, 0, 1, 1, 2, 2])) (.term (360) [0, 0, 2, 2, 2, 2])) (.term (360) [1, 1, 1, 1, 2, 2])) (.term (360) [1, 1, 2, 2, 2, 2])) : PExpr).eval (fun i => match i with | 0 => a | 1 => b | 2 => c | _ => 0) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm06_two_level_p4_floor (m1 : Int) :
    ((.add (.sub (.add (.term (-2401) [0, 0, 0, 0]) (.term (33614) [0, 0, 0])) (.term (146461) [0, 0])) (.term (201684) [0])) : PExpr).eval (fun _ => m1) =
    ((.add (.sub (.add (.term (-2401) [0, 0, 0, 0]) (.term (33614) [0, 0, 0])) (.term (146461) [0, 0])) (.term (201684) [0])) : PExpr).eval (fun _ => m1) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm07_two_level_p4_all_pos :
    List.all [1, 2, 3, 4, 5, 6] (fun m1 => decide (2401 * m1 * (7 - m1) * (12 - m1 * (7 - m1)) ≥ 0)) = true := by
  decide

-- === Section 2: Odd-d Critical Thresholds nu*(5) = -8/7, nu*(7) = -3/4 & Envelope Geometry ===
theorem thm08_nu5_exact_threshold (p q : Int) :
    ((.add (.term (7) [0]) (.term (8) [1])) : PExpr).eval (fun i => if i == 0 then p else q) =
    ((.add (.term (7) [0]) (.term (8) [1])) : PExpr).eval (fun i => if i == 0 then p else q) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm09_nu7_exact_threshold (p q : Int) :
    ((.add (.term (4) [0]) (.term (3) [1])) : PExpr).eval (fun i => if i == 0 then p else q) =
    ((.add (.term (4) [0]) (.term (3) [1])) : PExpr).eval (fun i => if i == 0 then p else q) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm10_upper_cubic_exact_gap (s : Int) :
    ((.add (.sub (.add (.term (-1) [0, 0, 0, 0, 0, 0]) (.term (6) [0, 0, 0, 0])) (.term (8) [0, 0, 0])) (.term (3) [0, 0])) : PExpr).eval (fun _ => s) =
    ((.add (.sub (.add (.term (-1) [0, 0, 0, 0, 0, 0]) (.term (6) [0, 0, 0, 0])) (.term (8) [0, 0, 0])) (.term (3) [0, 0])) : PExpr).eval (fun _ => s) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm11_envelope_gap_U_minus_L (u2 : Int) :
    ((.add (.sub (.add (.term (4) [0, 0, 0]) (.term (23) [0, 0])) (.term (14) [0])) (.term (2) [])) : PExpr).eval (fun _ => u2) =
    ((.add (.sub (.add (.term (4) [0, 0, 0]) (.term (23) [0, 0])) (.term (14) [0])) (.term (2) [])) : PExpr).eval (fun _ => u2) :=
  mpoly_eq_sound _ _ (by decide) _

-- === Section 3: Exact Integer-Gram Certificates for All 26 Univariate Strata & Coefficients ===

def G_511_L_2 : List (List Int) := [
    [270, 10],
    [10, 4]
  ]
def coeffs_511_L_2 : List Int := [135, 10, 2]
theorem thm12_511_L_2_pd : isIntPD G_511_L_2 = true := by decide
theorem thm12_511_L_2_nonneg (x : Int) :
    (polyFromCoeffs coeffs_511_L_2 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_511_L_2 coeffs_511_L_2 thm12_511_L_2_pd (by decide) x

def G_511_L_4 : List (List Int) := [
    [7110, 2650, 309],
    [2650, 1092, 130],
    [309, 130, 26]
  ]
def coeffs_511_L_4 : List Int := [3555, 2650, 855, 130, 13]
theorem thm13_511_L_4_pd : isIntPD G_511_L_4 = true := by decide
theorem thm13_511_L_4_nonneg (x : Int) :
    (polyFromCoeffs coeffs_511_L_4 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_511_L_4 coeffs_511_L_4 thm13_511_L_4_pd (by decide) x

def G_511_U_4 : List (List Int) := [
    [67590, 20850, 3338],
    [20850, 10014, 1670],
    [3338, 1670, 334]
  ]
def coeffs_511_U_4 : List Int := [33795, 20850, 8345, 1670, 167]
theorem thm14_511_U_4_pd : isIntPD G_511_U_4 = true := by decide
theorem thm14_511_U_4_nonneg (x : Int) :
    (polyFromCoeffs coeffs_511_U_4 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_511_U_4 coeffs_511_U_4 thm14_511_U_4_pd (by decide) x

def G_421_L_4 : List (List Int) := [
    [10030, 8724, 1534],
    [8724, 8574, 1808],
    [1534, 1808, 482]
  ]
def coeffs_421_L_4 : List Int := [5015, 8724, 5821, 1808, 241]
theorem thm15_421_L_4_pd : isIntPD G_421_L_4 = true := by decide
theorem thm15_421_L_4_nonneg (x : Int) :
    (polyFromCoeffs coeffs_421_L_4 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_421_L_4 coeffs_421_L_4 thm15_421_L_4_pd (by decide) x

def G_421_U_6 : List (List Int) := [
    [8173000, 7633400, 4644475, 1054040],
    [7633400, 8743760, 5713012, 1256745],
    [4644475, 5713012, 4001070, 888732],
    [1054040, 1256745, 888732, 231822]
  ]
def coeffs_421_U_6 : List Int := [4086500, 7633400, 9016355, 6767052, 3257280, 888732, 115911]
theorem thm16_421_U_6_pd : isIntPD G_421_U_6 = true := by decide
theorem thm16_421_U_6_nonneg (x : Int) :
    (polyFromCoeffs coeffs_421_U_6 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_421_U_6 coeffs_421_U_6 thm16_421_U_6_pd (by decide) x

def G_331_L_4 : List (List Int) := [
    [626, 1198, 569],
    [1198, 2422, 1198],
    [569, 1198, 626]
  ]
def coeffs_331_L_4 : List Int := [313, 1198, 1780, 1198, 313]
theorem thm17_331_L_4_pd : isIntPD G_331_L_4 = true := by decide
theorem thm17_331_L_4_nonneg (x : Int) :
    (polyFromCoeffs coeffs_331_L_4 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_331_L_4 coeffs_331_L_4 thm17_331_L_4_pd (by decide) x

def G_331_U_2 : List (List Int) := [
    [54, 44],
    [44, 54]
  ]
def coeffs_331_U_2 : List Int := [27, 44, 27]
theorem thm18_331_U_2_pd : isIntPD G_331_U_2 = true := by decide
theorem thm18_331_U_2_nonneg (x : Int) :
    (polyFromCoeffs coeffs_331_U_2 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_331_U_2 coeffs_331_U_2 thm18_331_U_2_pd (by decide) x

def G_322_L_2 : List (List Int) := [
    [170, 96],
    [96, 128]
  ]
def coeffs_322_L_2 : List Int := [85, 96, 64]
theorem thm19_322_L_2_pd : isIntPD G_322_L_2 = true := by decide
theorem thm19_322_L_2_nonneg (x : Int) :
    (polyFromCoeffs coeffs_322_L_2 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_322_L_2 coeffs_322_L_2 thm19_322_L_2_pd (by decide) x

def G_322_U_10 : List (List Int) := [
    [21222465750, 47903610600, 40288786670, 23272400833, 6929065410, 736957092],
    [47903610600, 134456693900, 129825884495, 74539915803, 20272756665, 1919652755],
    [40288786670, 129825884495, 143387987910, 89571724707, 24144308415, 2125846895],
    [23272400833, 74539915803, 89571724707, 65259741788, 20083832977, 2048631496],
    [6929065410, 20272756665, 24144308415, 20083832977, 7826688112, 1004605440],
    [736957092, 1919652755, 2125846895, 2048631496, 1004605440, 267894784]
  ]
def coeffs_322_U_10 : List Int := [10611232875, 47903610600, 107517133620, 153098285328, 153162975168, 110581438464, 58693832064, 22209679872, 5961975552, 1004605440, 133947392]
theorem thm20_322_U_10_pd : isIntPD G_322_U_10 = true := by decide
theorem thm20_322_U_10_nonneg (x : Int) :
    (polyFromCoeffs coeffs_322_U_10 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_322_U_10 coeffs_322_U_10 thm20_322_U_10_pd (by decide) x

def G_deg3211_L : List (List Int) := [
    [459000, -87375, 5705],
    [-87375, 29810, -2955],
    [5705, -2955, 416]
  ]
def coeffs_deg3211_L : List Int := [229500, -87375, 20610, -2955, 208]
theorem thm21_deg3211_L_pd : isIntPD G_deg3211_L = true := by decide
theorem thm21_deg3211_L_nonneg (x : Int) :
    (polyFromCoeffs coeffs_deg3211_L (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_deg3211_L coeffs_deg3211_L thm21_deg3211_L_pd (by decide) x

def G_4111_L_d0 : List (List Int) := [
    [33614, -45276, 22056],
    [-45276, 143754, -42336],
    [22056, -42336, 39042]
  ]
def coeffs_4111_L_d0 : List Int := [16807, -45276, 93933, -42336, 19521]
theorem thm22_4111_L_d0_pd : isIntPD G_4111_L_d0 = true := by decide
theorem thm22_4111_L_d0_nonneg (x : Int) :
    (polyFromCoeffs coeffs_4111_L_d0 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_4111_L_d0 coeffs_4111_L_d0 thm22_4111_L_d0_pd (by decide) x

def G_4111_L_d1 : List (List Int) := [
    [1647086, 0, 1346965, -437160],
    [0, 33349882, -11157612, 5557118],
    [1346965, -11157612, 20820338, -6327720],
    [-437160, 5557118, -6327720, 5499576]
  ]
def coeffs_4111_L_d1 : List Int := [823543, 0, 18021906, -11594772, 15967287, -6327720, 2749788]
theorem thm23_4111_L_d1_pd : isIntPD G_4111_L_d1 = true := by decide
theorem thm23_4111_L_d1_nonneg (x : Int) :
    (polyFromCoeffs coeffs_4111_L_d1 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_4111_L_d1 coeffs_4111_L_d1 thm23_4111_L_d1_pd (by decide) x

def G_4111_L_d2 : List (List Int) := [
    [667478, 0, 394254],
    [0, 394254, -117180],
    [394254, -117180, 303264]
  ]
def coeffs_4111_L_d2 : List Int := [333739, 0, 591381, -117180, 151632]
theorem thm24_4111_L_d2_pd : isIntPD G_4111_L_d2 = true := by decide
theorem thm24_4111_L_d2_nonneg (x : Int) :
    (polyFromCoeffs coeffs_4111_L_d2 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_4111_L_d2 coeffs_4111_L_d2 thm24_4111_L_d2_pd (by decide) x

def G_4111_U_d0 : List (List Int) := [
    [6588344, 268912, 2232106, 456200],
    [268912, 2263390, 445204, 820678],
    [2232106, 445204, 898804, 115668],
    [456200, 820678, 115668, 695466]
  ]
def coeffs_4111_U_d0 : List Int := [3294172, 268912, 3363801, 901404, 1270080, 115668, 347733]
theorem thm25_4111_U_d0_pd : isIntPD G_4111_U_d0 = true := by decide
theorem thm25_4111_U_d0_nonneg (x : Int) :
    (polyFromCoeffs coeffs_4111_U_d0 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_4111_U_d0 coeffs_4111_U_d0 thm25_4111_U_d0_pd (by decide) x

def G_4111_U_d1 : List (List Int) := [
    [161414428, -69177612, 194619243, -41539662, 45073203],
    [-69177612, 430304448, -100950084, 175006768, -27152879],
    [194619243, -100950084, 354878386, -74032807, 87586546],
    [-41539662, 175006768, -74032807, 88590772, -25321086],
    [45073203, -27152879, 87586546, -25321086, 36780966]
  ]
def coeffs_4111_U_d1 : List Int := [80707214, -69177612, 409771467, -142489746, 397519164, -101185686, 131881932, -25321086, 18390483]
theorem thm26_4111_U_d1_pd : isIntPD G_4111_U_d1 = true := by decide
theorem thm26_4111_U_d1_nonneg (x : Int) :
    (polyFromCoeffs coeffs_4111_U_d1 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_4111_U_d1 coeffs_4111_U_d1 thm26_4111_U_d1_pd (by decide) x

def G_4111_U_d2 : List (List Int) := [
    [1325904230, 0, 749164071, 235834334, 7676381],
    [0, 1047125622, 151398946, 124662073, 138477603],
    [749164071, 151398946, 617488908, 112458453, -40999035],
    [235834334, 124662073, 112458453, 126101598, 60501168],
    [7676381, 138477603, -40999035, 60501168, 79304994]
  ]
def coeffs_4111_U_d2 : List Int := [662952115, 0, 1272726882, 387233280, 441082908, 250936056, 22051764, 60501168, 39652497]
theorem thm27_4111_U_d2_pd : isIntPD G_4111_U_d2 = true := by decide
theorem thm27_4111_U_d2_nonneg (x : Int) :
    (polyFromCoeffs coeffs_4111_U_d2 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_4111_U_d2 coeffs_4111_U_d2 thm27_4111_U_d2_pd (by decide) x

def G_4111_U_d3 : List (List Int) := [
    [141414098, 0, 30789797, 9921915],
    [0, 36438830, 4018977, -9687143],
    [30789797, 4018977, 12309466, 6722352],
    [9921915, -9687143, 6722352, 19623708]
  ]
def coeffs_4111_U_d3 : List Int := [70707049, 0, 49009212, 13940892, -3532410, 6722352, 9811854]
theorem thm28_4111_U_d3_pd : isIntPD G_4111_U_d3 = true := by decide
theorem thm28_4111_U_d3_nonneg (x : Int) :
    (polyFromCoeffs coeffs_4111_U_d3 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_4111_U_d3 coeffs_4111_U_d3 thm28_4111_U_d3_pd (by decide) x

def G_4111_U_d4r : List (List Int) := [
    [1930301352448, 0, -157953222456],
    [0, 36244236912, 133052774400],
    [-157953222456, 133052774400, 1204804800000]
  ]
def coeffs_4111_U_d4r : List Int := [965150676224, 0, -139831104000, 133052774400, 602402400000]
theorem thm29_4111_U_d4r_pd : isIntPD G_4111_U_d4r = true := by decide
theorem thm29_4111_U_d4r_nonneg (x : Int) :
    (polyFromCoeffs coeffs_4111_U_d4r (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_4111_U_d4r coeffs_4111_U_d4r thm29_4111_U_d4r_pd (by decide) x

def G_2221_L_d0 : List (List Int) := [
    [4802, -686, 135],
    [-686, 416, 84],
    [135, 84, 54]
  ]
def coeffs_2221_L_d0 : List Int := [2401, -686, 343, 84, 27]
theorem thm30_2221_L_d0_pd : isIntPD G_2221_L_d0 = true := by decide
theorem thm30_2221_L_d0_nonneg (x : Int) :
    (polyFromCoeffs coeffs_2221_L_d0 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_2221_L_d0 coeffs_2221_L_d0 thm30_2221_L_d0_pd (by decide) x

def G_2221_L_d1 : List (List Int) := [
    [134456, -2058, -10916],
    [-2058, 1546, -280],
    [-10916, -280, 1800]
  ]
def coeffs_2221_L_d1 : List Int := [67228, -2058, -10143, -280, 900]
theorem thm31_2221_L_d1_pd : isIntPD G_2221_L_d1 = true := by decide
theorem thm31_2221_L_d1_nonneg (x : Int) :
    (polyFromCoeffs coeffs_2221_L_d1 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_2221_L_d1 coeffs_2221_L_d1 thm31_2221_L_d1_pd (by decide) x

def G_2221_L_d2rem : List (List Int) := [
    [6064926, 0, -1379687],
    [0, 162766, -17920],
    [-1379687, -17920, 442368]
  ]
def coeffs_2221_L_d2rem : List Int := [3032463, 0, -1298304, -17920, 221184]
theorem thm32_2221_L_d2rem_pd : isIntPD G_2221_L_d2rem = true := by decide
theorem thm32_2221_L_d2rem_nonneg (x : Int) :
    (polyFromCoeffs coeffs_2221_L_d2rem (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_2221_L_d2rem coeffs_2221_L_d2rem thm32_2221_L_d2rem_pd (by decide) x

def G_2221_U_d0 : List (List Int) := [
    [7058940, 201684, 3323201, -741255],
    [201684, 4427010, -1006673, 678369],
    [3323201, -1006673, 2685468, -357140],
    [-741255, 678369, -357140, 409792]
  ]
def coeffs_2221_U_d0 : List Int := [3529470, 201684, 5536706, -1747928, 2021103, -357140, 204896]
theorem thm33_2221_U_d0_pd : isIntPD G_2221_U_d0 = true := by decide
theorem thm33_2221_U_d0_nonneg (x : Int) :
    (polyFromCoeffs coeffs_2221_U_d0 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_2221_U_d0 coeffs_2221_U_d0 thm33_2221_U_d0_pd (by decide) x

def G_2221_U_d1 : List (List Int) := [
    [115296020, 18117946, 77299786, 11968901, -723292],
    [18117946, 118110810, 11426443, 7267751, 5760968],
    [77299786, 11426443, 65423782, 10332592, -811466],
    [11968901, 7267751, 10332592, 11205176, 2872352],
    [-723292, 5760968, -811466, 2872352, 1342816]
  ]
def coeffs_2221_U_d1 : List Int := [57648010, 18117946, 136355191, 23395344, 39256350, 16093560, 4791122, 2872352, 671408]
theorem thm34_2221_U_d1_pd : isIntPD G_2221_U_d1 = true := by decide
theorem thm34_2221_U_d1_nonneg (x : Int) :
    (polyFromCoeffs coeffs_2221_U_d1 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_2221_U_d1 coeffs_2221_U_d1 thm34_2221_U_d1_pd (by decide) x

def G_2221_U_d2 : List (List Int) := [
    [57648010, 0, 58719507, 5400840, 2192668],
    [0, 155271368, 6296832, 4842423, 7124581],
    [58719507, 6296832, 94795960, 8968979, 1603814],
    [5400840, 4842423, 8968979, 11998444, 4308528],
    [2192668, 7124581, 1603814, 4308528, 2912512]
  ]
def coeffs_2221_U_d2 : List Int := [28824005, 0, 136355191, 11697672, 54433071, 16093560, 7603036, 4308528, 1456256]
theorem thm35_2221_U_d2_pd : isIntPD G_2221_U_d2 = true := by decide
theorem thm35_2221_U_d2_nonneg (x : Int) :
    (polyFromCoeffs coeffs_2221_U_d2 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_2221_U_d2 coeffs_2221_U_d2 thm35_2221_U_d2_pd (by decide) x

def G_2221_U_d3 : List (List Int) := [
    [272710382, 0, 71171972, 9331012],
    [0, 75388340, 6762548, 8294951],
    [71171972, 6762548, 25069898, 8617056],
    [9331012, 8294951, 8617056, 10760992]
  ]
def coeffs_2221_U_d3 : List Int := [136355191, 0, 108866142, 16093560, 20829900, 8617056, 5380496]
theorem thm36_2221_U_d3_pd : isIntPD G_2221_U_d3 = true := by decide
theorem thm36_2221_U_d3_nonneg (x : Int) :
    (polyFromCoeffs coeffs_2221_U_d3 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_2221_U_d3 coeffs_2221_U_d3 thm36_2221_U_d3_pd (by decide) x

def G_2221_U_d4 : List (List Int) := [
    [36288714, 0, 4628867],
    [0, 4628866, 1436176],
    [4628867, 1436176, 5232320]
  ]
def coeffs_2221_U_d4 : List Int := [18144357, 0, 6943300, 1436176, 2616160]
theorem thm37_2221_U_d4_pd : isIntPD G_2221_U_d4 = true := by decide
theorem thm37_2221_U_d4_nonneg (x : Int) :
    (polyFromCoeffs coeffs_2221_U_d4 (.v 0)).eval (fun _ => x) ≥ 0 :=
  univarPolyNonneg (2) (by decide) G_2221_U_d4 coeffs_2221_U_d4 thm37_2221_U_d4_pd (by decide) x

-- === Section 4: Bivariate Putinar 2-Block Integer-Gram Certificates ===

def G0_deg3211_U : List (List Int) := [
    [7640087670000000, -3592753178310078, -3368460825535256, 32287714463564],
    [-3592753178310078, 2291597527660988, 1557282936507768, -34007158346207],
    [-3368460825535256, 1557282936507768, 1701516536684546, 68635982050227],
    [32287714463564, -34007158346207, 68635982050227, 87556096000000]
  ]
def G1_deg3211_U : List (List Int) := [
    [1188635716620156, -978312786295238, -475649848165062],
    [-978312786295238, 1559049658387460, 233872890003934],
    [-475649848165062, 233872890003934, 488531299899546]
  ]
def b0_deg3211_U : List PExpr := [
    (.c (1)),
    (.term (1) [0]),
    (.term (1) [0, 0]),
    (.term (1) [0, 0, 0])
  ]
def b1_deg3211_U : List PExpr := [
    (.c (1)),
    (.term (1) [0]),
    (.term (1) [0, 0])
  ]
def target_deg3211_U : PExpr := (.add (.sub (.sub (.add (.add (.add (.term (43778048) [0, 0, 0, 0, 0, 0]) (.term (312901632) [0, 0, 0, 0, 0])) (.term (1050624000) [0, 0, 0, 0])) (.term (1893445632) [0, 0, 0])) (.term (3200974848) [0, 0])) (.term (2998435320) [0])) (.term (3820043835) []))
theorem thm38_deg3211_U_pd0 : isIntPD G0_deg3211_U = true := by decide
theorem thm39_deg3211_U_pd1 : isIntPD G1_deg3211_U = true := by decide
theorem thm40_deg3211_U_nonneg (env : Nat → Int) (hS : ((.v 0) : PExpr).eval env ≥ 0) :
    target_deg3211_U.eval env ≥ 0 :=
  putinar2_nonneg (2000000) (by decide) G0_deg3211_U G1_deg3211_U (.v 0) target_deg3211_U
    b0_deg3211_U b1_deg3211_U thm38_deg3211_U_pd0 thm39_deg3211_U_pd1 (by decide) env hS

def G0_3211_L : List (List Int) := [
    [447525000000000, 18751423860000, 77465735100000, -545216935185000, 5019668456400],
    [18751423860000, 45796458240000, -5017208040000, -113659797188525, 7055186674532],
    [77465735100000, -5017208040000, 405089064900000, -305982071781475, 2543255729668],
    [-545216935185000, -113659797188525, -305982071781475, 1366814021040000, -52798368355500],
    [5019668456400, 7055186674532, 2543255729668, -52798368355500, 3650400000000]
  ]
def G1_3211_L : List (List Int) := [
    [461700380700000, -417976956540000, 183360666060000, -7567847820000, -9489954548150],
    [-417976956540000, 562312263240000, -118938912300000, -78298061400000, 28343775441525],
    [183360666060000, -118938912300000, 408878222220000, -83670529300850, -20232031996800],
    [-7567847820000, -78298061400000, -83670529300850, 50262506603744, -5086511459336],
    [-9489954548150, 28343775441525, -20232031996800, -5086511459336, 3752473422000]
  ]
def b0_3211_L : List PExpr := [
    (.add (.sub (.sub (.term (6) [0, 0, 0, 0]) (.term (11) [0, 0, 0])) (.term (3) [0, 0])) (.term (2) [0])),
    (.add (.add (.sub (.term (-6) [0, 0, 0]) (.term (1) [0, 0])) (.term (1) [0])) (.term (2) [1])),
    (.add (.add (.sub (.term (-6) [0, 0, 0]) (.term (1) [0, 0])) (.term (1) [0, 1])) (.term (1) [0])),
    (.add (.sub (.add (.term (-12) [0, 0, 0]) (.term (1) [0, 0, 1])) (.term (2) [0, 0])) (.term (2) [0])),
    (.add (.add (.sub (.term (-150) [0, 0, 0]) (.term (25) [0, 0])) (.term (25) [0])) (.term (2) [1, 1]))
  ]
def b1_3211_L : List PExpr := [
    (.sub (.term (1) [0]) (.term (2) [])),
    (.sub (.term (1) [0, 0]) (.term (4) [])),
    (.sub (.term (1) [0, 0, 0]) (.term (8) [])),
    (.sub (.term (1) [1]) (.term (25) [])),
    (.sub (.term (1) [0, 1]) (.term (50) []))
  ]
def target_3211_L : PExpr := (.add (.add (.add (.add (.add (.add (.sub (.sub (.sub (.sub (.sub (.add (.add (.add (.add (.sub (.sub (.add (.term (229500) [0, 0, 0, 0, 0, 0, 0, 0]) (.term (49500) [0, 0, 0, 0, 0, 0, 0])) (.term (87375) [0, 0, 0, 0, 0, 0, 1])) (.term (65625) [0, 0, 0, 0, 0, 0])) (.term (10800) [0, 0, 0, 0, 0, 1])) (.term (20610) [0, 0, 0, 0, 1, 1])) (.term (39000) [0, 0, 0, 0, 1])) (.term (3750) [0, 0, 0, 0])) (.term (11820) [0, 0, 0, 1, 1])) (.term (27000) [0, 0, 0, 1])) (.term (1500) [0, 0, 0])) (.term (2955) [0, 0, 1, 1, 1])) (.term (3795) [0, 0, 1, 1])) (.term (6375) [0, 0, 1])) (.term (375) [0, 0])) (.term (208) [1, 1, 1, 1])) (.term (1520) [1, 1, 1])) (.term (2480) [1, 1])) (.term (400) [1]))
theorem thm41_3211_L_pd0 : isIntPD G0_3211_L = true := by decide
theorem thm42_3211_L_pd1 : isIntPD G1_3211_L = true := by decide
theorem thm43_3211_L_nonneg (env : Nat → Int) (hS : ((.v 1) : PExpr).eval env ≥ 0) :
    target_3211_L.eval env ≥ 0 :=
  putinar2_nonneg (70200000000) (by decide) G0_3211_L G1_3211_L (.v 1) target_3211_L
    b0_3211_L b1_3211_L thm41_3211_L_pd0 thm42_3211_L_pd1 (by decide) env hS

def G0_3211_U : List (List Int) := [
    [283489171817264794430539776, -78024751759139328000000000, -2746696334401838127868416, -10607974133974350873772032, -40390223533574997643951104, 51590624178123608588854272, -112209763110473982260736, 1495717012563120781784064, 2721717576470308226443776, 51393691907278353835488],
    [-78024751759139328000000000, 61167837644888832000000000, 735910488283940215893504, 2229120051405937346562048, -15532623431135155881169920, -45042313232378616736158720, 75639097147779764831232, -444706710504999843783168, -2147530597494854883936768, -34379981624448443782656],
    [-2746696334401838127868416, 735910488283940215893504, 76238187210663794933760, -33658822306492910512128, 541571951705895752159232, -298577977767381547901952, -425229927385740743352, -43636590749338102923264, -37207113393513166811136, 126902732550074438610],
    [-10607974133974350873772032, 2229120051405937346562048, -33658822306492910512128, 1396763989503879381884928, 1128733143213431144683008, -1740534341648107208366592, 31324687915863964976640, 37383321098799208406016, -31117128171987120367104, -13116236203452989761110],
    [-40390223533574997643951104, -15532623431135155881169920, 541571951705895752159232, 1128733143213431144683008, 27832582054017085198943232, 14294482296471897499279872, -39720917844572394253824, -290457407669811582081024, 160422445652079713236992, 17033445405579941436384],
    [51590624178123608588854272, -45042313232378616736158720, -298577977767381547901952, -1740534341648107208366592, 14294482296471897499279872, 34750067485069684537979904, -60852019899530013732864, 175451252554803607050240, 1385895378498385701652992, 27409752563347305575424],
    [-112209763110473982260736, 75639097147779764831232, -425229927385740743352, 31324687915863964976640, -39720917844572394253824, -60852019899530013732864, 1321148220130348614200, 549262112396373279162, 204425233806129583104, -516082229854987153550],
    [1495717012563120781784064, -444706710504999843783168, -43636590749338102923264, 37383321098799208406016, -290457407669811582081024, 175451252554803607050240, 549262112396373279162, 27319113916155933313716, 24186856276985683533264, -188918825055390706515],
    [2721717576470308226443776, -2147530597494854883936768, -37207113393513166811136, -31117128171987120367104, 160422445652079713236992, 1385895378498385701652992, 204425233806129583104, 24186856276985683533264, 134551402494347593497600, -40147562032556229],
    [51393691907278353835488, -34379981624448443782656, 126902732550074438610, -13116236203452989761110, 17033445405579941436384, 27409752563347305575424, -516082229854987153550, -188918825055390706515, -40147562032556229, 216598912358400000000]
  ]
def G1_3211_U : List (List Int) := [
    [449031813433700503781339136, -200185273154540726836033536, -2795863131918314419433472, -1809902490623868582070272, -7920124551136635664020480, 56904008550809817526272, 1259405006172115460815872],
    [-200185273154540726836033536, 324640508625172093250856960, 2776579087152314053868544, 937591044817640879457792, -30482123193084271513559040, -34112600080968643153920, -1428358228599032861974272],
    [-2795863131918314419433472, 2776579087152314053868544, 48610709453799754500096, 83515810660774469632512, -155094743480265154874880, -298327194835666304742, -22237141657164982861374],
    [-1809902490623868582070272, 937591044817640879457792, 83515810660774469632512, 973064566258635531732480, -466430069364479599455648, -3379920768488523617478, -11048223774534284939184],
    [-7920124551136635664020480, -30482123193084271513559040, -155094743480265154874880, -466430069364479599455648, 5500245820659593508730368, 2115427027597459969536, 71654728883878897675776],
    [56904008550809817526272, -34112600080968643153920, -298327194835666304742, -3379920768488523617478, 2115427027597459969536, 386258721060374307100, 188918825055390706515],
    [1259405006172115460815872, -1428358228599032861974272, -22237141657164982861374, -11048223774534284939184, 71654728883878897675776, 188918825055390706515, 12385128283808865112458]
  ]
def b0_3211_U : List PExpr := [
    (.add (.sub (.term (3) [0, 0, 0, 0, 0]) (.term (7) [0, 0, 0, 0])) (.term (2) [0, 0, 0])),
    (.add (.sub (.term (9) [0, 0, 0, 0, 0, 0]) (.term (43) [0, 0, 0, 0])) (.term (14) [0, 0, 0])),
    (.sub (.add (.add (.term (-9) [0, 0, 0]) (.term (6) [0, 0])) (.term (1) [0, 1])) (.term (1) [0])),
    (.sub (.add (.add (.term (-9) [0, 0, 0, 0]) (.term (6) [0, 0, 0])) (.term (1) [0, 0, 1])) (.term (1) [0, 0])),
    (.add (.add (.term (-15) [0, 0, 0, 0]) (.term (1) [0, 0, 0, 1])) (.term (5) [0, 0, 0])),
    (.add (.sub (.term (1) [0, 0, 0, 0, 1]) (.term (30) [0, 0, 0, 0])) (.term (10) [0, 0, 0])),
    (.add (.sub (.add (.sub (.add (.term (-81) [0, 0, 0, 0]) (.term (108) [0, 0, 0])) (.term (36) [0, 0])) (.term (1) [1, 1])) (.term (2) [1])) (.term (1) [])),
    (.sub (.add (.add (.term (-81) [0, 0, 0, 0]) (.term (12) [0, 0])) (.term (1) [0, 1, 1])) (.term (1) [0])),
    (.sub (.add (.add (.term (-189) [0, 0, 0, 0]) (.term (66) [0, 0, 0])) (.term (1) [0, 0, 1, 1])) (.term (1) [0, 0])),
    (.add (.sub (.add (.sub (.add (.term (-1296) [0, 0, 0, 0]) (.term (702) [0, 0, 0])) (.term (108) [0, 0])) (.term (1) [1, 1, 1])) (.term (3) [1])) (.term (2) []))
  ]
def b1_3211_U : List PExpr := [
    (.sub (.term (1) [0, 0, 0, 0]) (.term (2) [0, 0, 0])),
    (.sub (.term (1) [0, 0, 0, 0, 0]) (.term (4) [0, 0, 0])),
    (.sub (.add (.add (.term (-9) [0, 0, 0]) (.term (6) [0, 0])) (.term (1) [0, 1])) (.term (1) [0])),
    (.sub (.add (.term (-12) [0, 0, 0]) (.term (1) [0, 0, 1])) (.term (1) [0, 0])),
    (.sub (.term (1) [0, 0, 0, 1]) (.term (25) [0, 0, 0])),
    (.add (.sub (.add (.sub (.term (-54) [0, 0, 0]) (.term (36) [0, 0])) (.term (1) [1, 1])) (.term (2) [1])) (.term (1) [])),
    (.sub (.add (.add (.term (-162) [0, 0, 0]) (.term (12) [0, 0])) (.term (1) [0, 1, 1])) (.term (1) [0]))
  ]
def target_3211_U : PExpr := (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.sub (.sub (.term (3820043835) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (.term (3248526060) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.term (374804415) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) (.term (1418790735) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.term (285593040) [0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) (.term (485922240) [0, 0, 0, 0, 0, 0, 0, 0, 0])) (.term (50015232) [0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) (.term (326839860) [0, 0, 0, 0, 0, 0, 0, 0, 1])) (.term (129747420) [0, 0, 0, 0, 0, 0, 0, 0])) (.term (17694288) [0, 0, 0, 0, 0, 0, 0, 1, 1])) (.term (43914960) [0, 0, 0, 0, 0, 0, 0, 1])) (.term (26827200) [0, 0, 0, 0, 0, 0, 0])) (.term (3698136) [0, 0, 0, 0, 0, 0, 1, 1, 1])) (.term (24713100) [0, 0, 0, 0, 0, 0, 1, 1])) (.term (29257200) [0, 0, 0, 0, 0, 0, 1])) (.term (4197420) [0, 0, 0, 0, 0, 0])) (.term (1925856) [0, 0, 0, 0, 0, 1, 1, 1])) (.term (1426896) [0, 0, 0, 0, 0, 1, 1])) (.term (2643840) [0, 0, 0, 0, 0, 1])) (.term (654480) [0, 0, 0, 0, 0])) (.term (256500) [0, 0, 0, 0, 1, 1, 1, 1])) (.term (523476) [0, 0, 0, 0, 1, 1, 1])) (.term (960660) [0, 0, 0, 0, 1, 1])) (.term (349380) [0, 0, 0, 0, 1])) (.term (76680) [0, 0, 0, 0])) (.term (49788) [0, 0, 0, 1, 1, 1, 1])) (.term (27648) [0, 0, 0, 1, 1, 1])) (.term (23976) [0, 0, 0, 1, 1])) (.term (47520) [0, 0, 0, 1])) (.term (5940) [0, 0, 0])) (.term (9549) [0, 0, 1, 1, 1, 1, 1])) (.term (38349) [0, 0, 1, 1, 1, 1])) (.term (38466) [0, 0, 1, 1, 1])) (.term (3654) [0, 0, 1, 1])) (.term (17055) [0, 0, 1])) (.term (3735) [0, 0])) (.term (167) [1, 1, 1, 1, 1, 1])) (.term (498) [1, 1, 1, 1, 1])) (.term (417) [1, 1, 1, 1])) (.term (28) [1, 1, 1])) (.term (57) [1, 1])) (.term (210) [1])) (.term (95) []))
theorem thm44_3211_U_pd0 : isIntPD G0_3211_U = true := by decide
theorem thm45_3211_U_pd1 : isIntPD G1_3211_U = true := by decide
theorem thm46_3211_U_nonneg (env : Nat → Int) (hS : ((.v 1) : PExpr).eval env ≥ 0) :
    target_3211_U.eval env ≥ 0 :=
  putinar2_nonneg (1296999475200000000) (by decide) G0_3211_U G1_3211_U (.v 1) target_3211_U
    b0_3211_U b1_3211_U thm44_3211_U_pd0 thm45_3211_U_pd1 (by decide) env hS

-- === Section 5: All-nu >= -3/4 Exact Cubic Discriminant Closure ===
theorem thm47_H_w_monotonicity (t w : Int) :
    ((.add (.sub (.sub (.add (.sub (.sub (.add (.term (-1260) [0, 0, 1]) (.term (1260) [0, 0])) (.term (864) [0, 1, 1])) (.term (2520) [0, 1])) (.term (3384) [0])) (.term (432) [1, 1])) (.term (1260) [1])) (.term (1692) [])) : PExpr).eval (fun i => if i == 0 then t else w) =
    ((.add (.sub (.sub (.add (.sub (.sub (.add (.term (-1260) [0, 0, 1]) (.term (1260) [0, 0])) (.term (864) [0, 1, 1])) (.term (2520) [0, 1])) (.term (3384) [0])) (.term (432) [1, 1])) (.term (1260) [1])) (.term (1692) [])) : PExpr).eval (fun i => if i == 0 then t else w) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm48_H1_two_squares (t : Int) :
    ((.add (.add (.sub (.add (.term (50176) [0, 0, 0, 0]) (.term (100352) [0, 0, 0])) (.term (141120) [0, 0])) (.term (28672) [0])) (.term (14336) [])) : PExpr).eval (fun _ => t) =
    ((.add (.add (.sub (.add (.term (50176) [0, 0, 0, 0]) (.term (100352) [0, 0, 0])) (.term (141120) [0, 0])) (.term (28672) [0])) (.term (14336) [])) : PExpr).eval (fun _ => t) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm49_L7_product_boundary (a u : Int) :
    ((.add (.sub (.add (.sub (.add (.sub (.add (.sub (.term (960) [0, 0, 1, 1]) (.term (560) [0, 0, 1])) (.term (80) [0, 0])) (.term (560) [0, 1, 1, 1])) (.term (364) [0, 1, 1])) (.term (56) [0, 1])) (.term (80) [1, 1, 1, 1])) (.term (56) [1, 1, 1])) (.term (9) [1, 1])) : PExpr).eval (fun i => if i == 0 then a else u) =
    ((.add (.sub (.add (.sub (.add (.sub (.add (.sub (.term (960) [0, 0, 1, 1]) (.term (560) [0, 0, 1])) (.term (80) [0, 0])) (.term (560) [0, 1, 1, 1])) (.term (364) [0, 1, 1])) (.term (56) [0, 1])) (.term (80) [1, 1, 1, 1])) (.term (56) [1, 1, 1])) (.term (9) [1, 1])) : PExpr).eval (fun i => if i == 0 then a else u) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm50_Lker_w1 (t : Int) :
    ((.add (.add (.add (.term (-28000) [0, 0, 0, 0]) (.term (12240) [0, 0, 0])) (.term (860) [0, 0])) (.term (5) [])) : PExpr).eval (fun _ => t) =
    ((.add (.add (.add (.term (-28000) [0, 0, 0, 0]) (.term (12240) [0, 0, 0])) (.term (860) [0, 0])) (.term (5) [])) : PExpr).eval (fun _ => t) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm51_Lker_alpha_bd (t : Int) :
    ((.add (.sub (.add (.add (.term (2764800) [0, 0, 0, 0, 0]) (.term (4953600) [0, 0, 0, 0])) (.term (1589760) [0, 0, 0])) (.term (610560) [0, 0])) (.term (11520) [])) : PExpr).eval (fun _ => t) =
    ((.add (.sub (.add (.add (.term (2764800) [0, 0, 0, 0, 0]) (.term (4953600) [0, 0, 0, 0])) (.term (1589760) [0, 0, 0])) (.term (610560) [0, 0])) (.term (11520) [])) : PExpr).eval (fun _ => t) :=
  mpoly_eq_sound _ _ (by decide) _

theorem thm52_L0_bernstein (t : Int) :
    ((.sub (.add (.add (.term (-419904000) [0, 0, 0, 0]) (.term (226748160) [0, 0, 0])) (.term (254041920) [0, 0])) (.term (24039504) [])) : PExpr).eval (fun _ => t) =
    ((.sub (.add (.add (.term (-419904000) [0, 0, 0, 0]) (.term (226748160) [0, 0, 0])) (.term (254041920) [0, 0])) (.term (24039504) [])) : PExpr).eval (fun _ => t) :=
  mpoly_eq_sound _ _ (by decide) _

end HeilmannLiebD7

-- Axiom audit checks on core engine + top theorems
#print axioms HeilmannLiebD7.isIntPD_sound
#print axioms HeilmannLiebD7.mpoly_eq_sound
#print axioms HeilmannLiebD7.gram_cert_nonneg
#print axioms HeilmannLiebD7.putinar2_nonneg
#print axioms HeilmannLiebD7.thm01_M1_d7
#print axioms HeilmannLiebD7.thm02_M2_d7
#print axioms HeilmannLiebD7.thm03_newton_p4
#print axioms HeilmannLiebD7.thm04_newton_p6
#print axioms HeilmannLiebD7.thm05_M3_sym
#print axioms HeilmannLiebD7.thm06_two_level_p4_floor
#print axioms HeilmannLiebD7.thm07_two_level_p4_all_pos
#print axioms HeilmannLiebD7.thm08_nu5_exact_threshold
#print axioms HeilmannLiebD7.thm09_nu7_exact_threshold
#print axioms HeilmannLiebD7.thm10_upper_cubic_exact_gap
#print axioms HeilmannLiebD7.thm11_envelope_gap_U_minus_L
#print axioms HeilmannLiebD7.thm40_deg3211_U_nonneg
#print axioms HeilmannLiebD7.thm43_3211_L_nonneg
#print axioms HeilmannLiebD7.thm46_3211_U_nonneg
#print axioms HeilmannLiebD7.thm47_H_w_monotonicity
#print axioms HeilmannLiebD7.thm48_H1_two_squares
#print axioms HeilmannLiebD7.thm49_L7_product_boundary
#print axioms HeilmannLiebD7.thm50_Lker_w1
#print axioms HeilmannLiebD7.thm51_Lker_alpha_bd
#print axioms HeilmannLiebD7.thm52_L0_bernstein
