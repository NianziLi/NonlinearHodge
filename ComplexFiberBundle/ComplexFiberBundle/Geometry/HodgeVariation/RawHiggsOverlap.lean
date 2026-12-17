import ComplexFiberBundle.Geometry.HodgeVariation.RawHiggsBlock

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]


namespace Patch

/-- Write the transformation of real coordinates in two holomorphic
submersion charts. -/
def transition (C D : Patch B F E Z) (f : B × E → B × E) : B × F → B × F :=
  D.c ∘ f ∘ C.c.symm

/-- Transformation law of a relative one-form in holomorphic charts.
The constant coefficient change R also allows the adjoint action. -/
def Preserves (C D : Patch B F E Z) (f : B × E → B × E) (p : B × E)
    (R : Z →L[ℂ] Z) : Prop :=
  ∀ v : F, D.a (D.c (f p))
      ((fderiv ℂ (C.transition D f) (C.c p) (0,v)).2) = R (C.a (C.c p) v)

variable {C D : Patch B F E Z} {p : B × E} {f : B × E → B × E}

theorem derivative_transfer (hc : p ∈ C.c.source) (hd : f p ∈ D.c.source)
    (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℂ (C.transition D f) (C.c p)) (w : B × E) :
    fderiv ℂ (C.transition D f) (C.c p) (fderiv ℝ C.c p w) =
      fderiv ℝ D.c (f p) (fderiv ℝ f p w) := by
  have h₁ := (C.smooth.contDiffAt (C.c.open_source.mem_nhds hc)).differentiableAt (by simp)
  have h₂ := (D.smooth.contDiffAt (D.c.open_source.mem_nhds hd)).differentiableAt (by simp)
  have a := (hg.hasFDerivAt.restrictScalars ℝ).comp p h₁.hasFDerivAt
  have b := h₂.hasFDerivAt.comp p hf.hasFDerivAt
  have he : (C.transition D f ∘ C.c) =ᶠ[𝓝 p] D.c ∘ f := by
    filter_upwards [C.c.open_source.eventually_mem hc] with q hq
    simp only [transition,Function.comp_apply,C.c.left_inv hq]
  exact DFunLike.congr_fun (a.unique (b.congr_of_eventuallyEq he)) w

theorem tensor_natural (hc : p ∈ C.c.source) (hd : f p ∈ D.c.source)
    (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℂ (C.transition D f) (C.c p)) (w : B × E) :
    fderiv ℝ f p (C.I p w) = D.I (f p) (fderiv ℝ f p w) := by
  apply D.deriv_injective (f p) hd
  rw [D.coord_I _ hd,← derivative_transfer hc hd hf hg,
    ← derivative_transfer hc hd hf hg,C.coord_I _ hc,map_smul]

theorem form_natural {R : Z →L[ℂ] Z} (hc : p ∈ C.c.source) (hd : f p ∈ D.c.source)
    (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℂ (C.transition D f) (C.c p))
    (ha : Preserves C D f p R) (u v : E)
    (hv : fderiv ℝ f p (0,u) = (0,v)) :
    D.Φ (f p) v = R (C.Φ p u) := by
  have he := ha (fderiv ℝ C.c p (0,u)).2
  have h0 : (0,(fderiv ℝ C.c p (0,u)).2) = fderiv ℝ C.c p (0,u) :=
    Prod.ext (C.fst_deriv p hc (0,u)).symm rfl
  rw [h0,derivative_transfer hc hd hf hg,hv] at he
  exact he

end Patch

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
