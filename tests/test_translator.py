import subprocess
from pathlib import Path

def run_translator(src_code: str):
    src_path = Path('tmp_src.py')
    dst_path = Path('tmp_out.lean')
    src_path.write_text(src_code)
    subprocess.run(['python3', 'src/morph_translator.py', str(src_path), str(dst_path)], check=True)
    return dst_path.read_text()

def test_simple_add():
    out = run_translator('1 + 2')
    assert 'Expr.add Expr.int 1 Expr.int 2' in out

def test_variable():
    out = run_translator('x')
    assert 'Expr.var "x"' in out

def test_let():
    out = run_translator('a = 3')
    # placeholder body yields int 0
    assert 'Expr.letE "a" Expr.int 3 Expr.int 0' in out

if __name__ == '__main__':
    test_simple_add(); test_variable(); test_let();
    print('All tests passed')
