import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'src'))
from verify_hl_d7_exact import ast_audit, verify_all

def test_zero_float_ast_audit():
    src = Path(__file__).resolve().parent.parent / 'src' / 'verify_hl_d7_exact.py'
    assert ast_audit(src) == (0, 0, 0)

def test_all_exact_certificates():
    res = verify_all()
    assert res['C01_full_7D_M1_M2_M3'] is True
    assert res['C02_newton_e4_affinity'] is True
    assert res['C03_nu5_nu7_sharp_floors'] is True
    assert res['C04_26_univar_int_grams'] == 26
    assert res['C05_3_bivar_putinar_int_grams'] == 3
    assert res['C06_exact_cubic_closure'] is True
    assert res['C07_exact_rational_roots_checks'] == 175
