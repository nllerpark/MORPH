-- source fingerprint: c6bc75018062d55090ecf1d3396bf68fb51398f0a800479f525dc983e3218756
-- morph statement hash: cbaf1da530d4a42202e8484baf58eb02d05c2b1b82c586293e86bffa6aee110d
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_K_matrix_det (A : Morph.Mat2 Int) (B : Morph.Mat2 Int) : ((Morph.Mat2.det (A * B)) = ((Morph.Mat2.det A) * (Morph.Mat2.det B))) := by
  have h1 : ((Morph.Mat2.det (A * B)) = ((Morph.Mat2.det A) * (Morph.Mat2.det B))) := by
    exact Morph.Mat2.det_mul A B
  exact h1

#print axioms bench_K_matrix_det

end MorphGenerated
