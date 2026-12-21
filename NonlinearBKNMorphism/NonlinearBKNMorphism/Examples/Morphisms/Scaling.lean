import NonlinearBKNMorphism.Examples.Morphisms.Line

/-!
# Scaling morphisms on the trivial line bundle

The base and fiber are complex lines. For each c the morphism
(s,z) ↦ (s,cz) intertwines the Higgs vector field z∂z and the real horizontal
lifts (v,(v+conj v)z). Both normal operators vanish, while the Higgs
field at (0,1) is nonzero. These tests concern the pointwise criteria,
which do not assume compactness.
-/

open scoped Manifold ContDiff ComplexConjugate
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs.Line

noncomputable section

private theorem mul_I_sq (p : Plane) : Complex.I • Complex.I • p = -p := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem projection_I (x p : Plane) :
    bundleD (B := ℂ) (V := ℂ) π x (Complex.I • p) =
      Complex.I • bundleD (B := ℂ) (V := ℂ) π x p := by
  exact (projection x (Complex.I • p)).trans
    (congrArg (fun z : ℂ => Complex.I • z) (projection x p).symm)

def total : TotalJ bundle where
  J _ := (Complex.I • (LinearMap.id : Plane →ₗ[ℂ] Plane)).restrictScalars ℝ
  square _ a := mul_I_sq a
  vertical x a := by
    apply Prod.ext
    · change Complex.I * (a.val : Plane).1 = 0
      rw [vert_zero x a, mul_zero]
    · rfl
  base x a := projection_I x a

def field : HiggsTensor bundle where
  theta x := (coord x).symm.toLinearMap.comp (x.2 • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
  linear_I x b := by
    apply (coord x).injective
    change x.2 * (Complex.I * b) = Complex.I * (x.2 * b)
    ring

theorem field_nonzero : field.theta (0,1) 1 ≠ 0 := by
  intro h
  have e := congrArg (coord (0,1)) h
  change (1 : ℂ) * 1 = 0 at e
  simp at e

def connection : Horizontal bundle where
  lift x := (LinearMap.id : ℂ →ₗ[ℝ] ℂ).prod
    (x.2 • (LinearMap.id + Complex.conjAe.toLinearMap))
  base x _ := (projection x _).trans rfl

def scaleLinear (c : ℂ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℂ ℂ)

def scale (c : ℂ) : SmoothMorphism bundle bundle where
  map := scaleLinear c
  smooth := contMDiff_iff_contDiff.mpr (scaleLinear c).contDiff
  over := rfl

theorem d_scale (c : ℂ) (x : Plane) (v : RealT ℂ ℂ x) :
    ((scale c).d x v : Plane) = ((v : Plane).1, c * (v : Plane).2) := by
  change (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (scaleLinear c) x : Plane →L[ℝ] Plane) v = _
  rw [mfderiv_eq_fderiv, (scaleLinear c).fderiv]
  rfl

theorem scale_higgs (c : ℂ) : (scale c).IsHiggs total total field field := by
  constructor
  · intro x a
    rw [d_scale, d_scale]
    apply Prod.ext
    · rfl
    · change c * (Complex.I * (a : Plane).2) = Complex.I * (c * (a : Plane).2)
      ring
  · intro x b
    apply Subtype.ext
    rw [SmoothMorphism.dv_val, d_scale]
    apply Prod.ext
    · rfl
    · change c * (x.2 * b) = (c * x.2) * b
      ring

theorem scale_flat (c : ℂ) : (scale c).IsFlat connection connection := by
  intro x b
  rw [d_scale]
  apply Prod.ext
  · rfl
  · change c * (x.2 * (b + conj b)) = (c * x.2) * (b + conj b)
    ring

abbrev Hilbert := WithLp 2 Plane

def localFrame : Fin 2 → Plane := fun i => if i = 0 then (1,0) else (0,1)

theorem spans (x : Plane) : Submodule.span ℝ (Set.range localFrame ∪
    Set.range (total.J x ∘ localFrame)) = (⊤ : Submodule ℝ Plane) := by
  let M := Submodule.span ℝ (Set.range localFrame ∪ Set.range (total.J x ∘ localFrame))
  have h (i : Fin 2) : localFrame i ∈ M := Submodule.subset_span (Or.inl ⟨i,rfl⟩)
  have hi (i : Fin 2) : Complex.I • localFrame i ∈ M :=
    Submodule.subset_span (Or.inr ⟨i,rfl⟩)
  have hz (i : Fin 2) (z : ℂ) : z • localFrame i ∈ M := by
    have he : z • localFrame i =
        z.re • localFrame i + z.im • (Complex.I • localFrame i) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul z.im, smul_smul, ← add_smul,
        Complex.re_add_im]
    rw [he]
    exact M.add_mem (M.smul_mem _ (h i)) (M.smul_mem _ (hi i))
  refine top_unique ?_
  rintro ⟨a,b⟩ _
  have e : (a,b) = a • localFrame 0 + b • localFrame 1 := by
    simp [localFrame, Prod.smul_mk, smul_eq_mul]
  rw [e]
  exact M.add_mem (hz _ _) (hz _ _)

def chart (c : ℂ) : GraphChart (scale c) total (fun _ => Hilbert) 2 where
  frame _ := localFrame
  spans := spans
  identify x := ((coord x).prodCongr (coord ((scale c).map x))).trans
    (WithLp.linearEquiv 2 ℝ Plane).symm
  complex _ _ _ := rfl
  tangent _ := ((c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).graph).comap
    (WithLp.linearEquiv 2 ℂ Plane).toLinearMap
  image x y := by
    rw [Submodule.mem_comap, LinearMap.mem_graph_iff, LinearMap.mem_graph_iff]
    refine Iff.trans ?_ ((coord ((scale c).map x)).injective.eq_iff (a := y.2)
      (b := (scale c).dv x y.1))
    change (y.2.val : Plane).2 = c * (y.1.val : Plane).2 ↔
      (y.2.val : Plane).2 = (((scale c).dv x y.1).val : Plane).2
    rw [SmoothMorphism.dv_val, d_scale]

/-- A direct application of both morphism criteria to the same graph. -/
theorem scale_normal (c : ℂ) (x : Plane) (i : Fin 2) :
    let u := ((chart c).coeff total field field connection connection x i).normal
      ((chart c).tangent x)
    u.IsFlat ∧ u.IsHiggs := by
  have hf := (scale c).fiberwise_of_pseudoholomorphic total total (scale_higgs c).1
  exact ⟨((chart c).flat_iff total field field connection connection hf).mp (scale_flat c) x i,
    ((chart c).higgs_iff total field field connection connection hf).mp (scale_higgs c) x i⟩


end

end NonlinearBKNMorphism.Graphs.Line
