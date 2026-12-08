import ast
import sys
from pathlib import Path

# Minimal language AST nodes
class Expr: pass
class IntLit(Expr):
    def __init__(self, n): self.n=n
class Var(Expr):
    def __init__(self, name): self.name=name
class BinOp(Expr):
    def __init__(self, op, left, right): self.op=op; self.left=left; self.right=right
class Let(Expr):
    def __init__(self, name, value, body): self.name=name; self.value=value; self.body=body

# translate Python ast to our Expr

def py_to_expr(node):
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return IntLit(node.value)
    if isinstance(node, ast.Name):
        return Var(node.id)
    if isinstance(node, ast.BinOp):
        left = py_to_expr(node.left)
        right = py_to_expr(node.right)
        if isinstance(node.op, ast.Add): op="add"
        elif isinstance(node.op, ast.Sub): op="sub"
        elif isinstance(node.op, ast.Mult): op="mul"
        else: raise NotImplementedError(f"op {node.op}")
        return BinOp(op, left, right)
    if isinstance(node, ast.Assign) and len(node.targets)==1:
        name = node.targets[0].id
        return Let(name, py_to_expr(node.value), None)  # body to be filled later
    raise NotImplementedError(f"node {type(node)}")

# render to Lean syntax
def render(expr):
    if isinstance(expr, IntLit):
        return f"Expr.int {expr.n}"
    if isinstance(expr, Var):
        return f"Expr.var \"{expr.name}\""
    if isinstance(expr, BinOp):
        left = render(expr.left)
        right = render(expr.right)
        return f"Expr.{expr.op} {left} {right}"
    if isinstance(expr, Let):
        body = render(expr.body) if expr.body else "Expr.int 0"  # placeholder
        return f"Expr.letE \"{expr.name}\" {render(expr.value)} {body}"
    raise ValueError

def translate(source: str, out_path: Path):
    tree = ast.parse(source)
    # Assume a single expression or assignment chain
    exprs=[]
    lets=[]
    for stmt in tree.body:
        if isinstance(stmt, ast.Expr):
            exprs.append(py_to_expr(stmt.value))
        elif isinstance(stmt, ast.Assign):
            # build let chain; render() supplies the documented placeholder
            # body (Expr.int 0) when a let is not followed by an expression
            lets.append(py_to_expr(stmt))
    # For demo take first expr; an assignment-only source yields the first let
    if not exprs and lets:
        exprs.append(lets[0])
    if not exprs:
        raise ValueError("no expression found")
    lean_expr = render(exprs[0])
    out_path.write_text(f"import Morphed\nopen Morphed\n#eval eval [] {lean_expr}\n")

if __name__ == "__main__":
    src = Path(sys.argv[1])
    dst = Path(sys.argv[2])
    translate(src.read_text(), dst)
