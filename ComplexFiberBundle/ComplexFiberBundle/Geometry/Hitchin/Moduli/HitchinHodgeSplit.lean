import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinSlice
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach

/-! # The Hilbert deformation splitting for the Hitchin solution slice -/

noncomputable section

open Filter LinearMap
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {𝕜 : Type*} [RCLike 𝕜]
variable {G E F : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Bounded Hilbert deformation operators at a regularly stable point,
after the central infinitesimal gauge automorphisms have been removed. -/
structure HilbertDeformation (G E F : Type*)
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] where
  gauge : G →L[𝕜] E
  residual : E →L[𝕜] F
  complex : ∀ ξ, residual (gauge ξ) = 0
  gauge_injective : Function.Injective gauge
  gauge_closed : IsClosed (Set.range gauge)
  residual_surjective : Function.Surjective residual

section AdjointEstimate

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- A lower bound for the adjoint yields a bounded right inverse. Invert
the adjoint on its closed image, extend the left inverse by orthogonal
projection, and then take adjoints. -/
theorem exists_rightInverse_of_adjoint_bound (A : E →L[𝕜] Y) {C : NNReal}
    (estimate : ∀ y, ‖y‖ ≤ C * ‖A.adjoint y‖) :
    ∃ S : Y →L[𝕜] E, A.comp S = ContinuousLinearMap.id 𝕜 Y := by
  have anti := A.adjoint.antilipschitz_of_bound estimate
  have closed := anti.isClosed_range A.adjoint.uniformContinuous
  let R := LinearMap.range A.adjoint.toLinearMap
  letI : CompleteSpace R := closed.completeSpace_coe
  let e := A.adjoint.equivRange anti.injective closed
  let B := e.symm.toContinuousLinearMap.comp R.orthogonalProjectionOnto
  have left : B.comp A.adjoint = ContinuousLinearMap.id 𝕜 Y := by
    apply ContinuousLinearMap.ext
    intro y
    change e.symm (R.orthogonalProjectionOnto (A.adjoint y)) = y
    have base : (e y : E) = A.adjoint y := rfl
    rw [← base, R.orthogonalProjectionOnto_mem_subspace_eq_self, e.symm_apply_apply]
  refine ⟨B.adjoint, ?_⟩
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_id] using
    congrArg (fun L : Y →L[𝕜] Y => L.adjoint) left

/-- Elliptic estimates for the infinitesimal gauge operator and the
adjoint residual are sufficient for the two Hodge isomorphisms. -/
def HilbertDeformation.ofEstimates (gauge : G →L[𝕜] E) (residual : E →L[𝕜] Y)
    (complex : ∀ ξ, residual (gauge ξ) = 0) {C₀ C₁ : NNReal}
    (gauge_bound : ∀ ξ, ‖ξ‖ ≤ C₀ * ‖gauge ξ‖)
    (adjoint_bound : ∀ z, ‖z‖ ≤ C₁ * ‖residual.adjoint z‖) :
    HilbertDeformation (𝕜 := 𝕜) G E Y where
  gauge := gauge
  residual := residual
  complex := complex
  gauge_injective := (gauge.antilipschitz_of_bound gauge_bound).injective
  gauge_closed := (gauge.antilipschitz_of_bound gauge_bound).isClosed_range gauge.uniformContinuous
  residual_surjective := by
    obtain ⟨S,right⟩ := exists_rightInverse_of_adjoint_bound residual adjoint_bound
    intro z
    exact ⟨S z, congrArg (fun g : Y →L[𝕜] Y => g z) right⟩

end AdjointEstimate

namespace HilbertDeformation

variable (D : HilbertDeformation (𝕜 := 𝕜) G E F)

/-- The kernel of the bounded residual derivative. -/
def Kernel : Submodule 𝕜 E := LinearMap.ker D.residual.toLinearMap

instance : CompleteSpace D.Kernel := (ContinuousLinearMap.isClosed_ker D.residual).completeSpace_coe

/-- Regard the infinitesimal gauge action as taking values in the
kernel of the linearized residual. -/
def gaugeInKernel : G →L[𝕜] D.Kernel :=
  D.gauge.codRestrict D.Kernel D.complex

/-- The harmonic space, defined inside the kernel of the linearized residual. -/
def Harmonic : Submodule 𝕜 D.Kernel :=
  (LinearMap.range D.gaugeInKernel.toLinearMap)ᗮ

/-- The normal complement of the kernel of the linearized residual. -/
def Normal : Submodule 𝕜 E := D.Kernelᗮ

def harmonicInclusion : D.Harmonic →L[𝕜] E :=
  D.Kernel.subtypeL.comp D.Harmonic.subtypeL

instance : CompleteSpace D.Harmonic :=
  (LinearMap.range D.gaugeInKernel.toLinearMap).isClosed_orthogonal.completeSpace_coe

instance : CompleteSpace D.Normal :=
  D.Kernel.isClosed_orthogonal.completeSpace_coe

omit [CompleteSpace G] [CompleteSpace E] in
private theorem gaugeInKernel_closed :
    IsClosed (LinearMap.range D.gaugeInKernel.toLinearMap : Set D.Kernel) := by
  have h : (LinearMap.range D.gaugeInKernel.toLinearMap : Set D.Kernel) =
      (Subtype.val : D.Kernel → E) ⁻¹' Set.range D.gauge := by
    ext u
    change (∃ ξ, D.gaugeInKernel ξ = u) ↔ ∃ ξ, D.gauge ξ = (u : E)
    exact ⟨fun ⟨ξ,hξ⟩ => ⟨ξ, congrArg Subtype.val hξ⟩,
      fun ⟨ξ,hξ⟩ => ⟨ξ, Subtype.ext hξ⟩⟩
  rw [h]
  exact D.gauge_closed.preimage continuous_subtype_val

/-- Orthogonal projection first onto the equation kernel, and then onto
the gauge range inside that kernel, gives the Hodge coordinates. -/
def coordinates : (G × (D.Harmonic × D.Normal)) ≃L[𝕜] E := by
  let R := LinearMap.range D.gaugeInKernel.toLinearMap
  letI : CompleteSpace R := D.gaugeInKernel_closed.completeSpace_coe
  have gaugeKer : LinearMap.ker D.gaugeInKernel.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun _ _ h => D.gauge_injective (congrArg Subtype.val h)
  let gaugeAndHarmonic : (G × D.Harmonic) ≃L[𝕜] D.Kernel :=
    D.gaugeInKernel.coprodSubtypeLEquivOfIsCompl (G := D.Harmonic)
      (Submodule.isCompl_orthogonal (K := R)) gaugeKer
  let kernelAndNormal : (D.Kernel × D.Normal) ≃L[𝕜] E :=
    D.Kernel.subtypeL.coprodSubtypeLEquivOfIsCompl (G := D.Normal)
      (by rw [Submodule.range_subtypeL]; exact Submodule.isCompl_orthogonal (K := D.Kernel))
      D.Kernel.ker_subtypeL
  let reorder := (LinearIsometryEquiv.prodAssoc 𝕜 G D.Harmonic D.Normal).symm
  exact (reorder.toContinuousLinearEquiv.trans
    (gaugeAndHarmonic.prodCongr (ContinuousLinearEquiv.refl 𝕜 D.Normal))).trans kernelAndNormal

theorem coordinates_apply (p : G × (D.Harmonic × D.Normal)) :
    D.coordinates p = (D.gauge p.1 + D.harmonicInclusion p.2.1) + (p.2.2 : E) :=
  rfl

variable [CompleteSpace F]

/-- On the normal space, the residual derivative has trivial kernel
and is surjective by orthogonal decomposition. -/
def normalResidual : D.Normal ≃L[𝕜] F := by
  let L := D.residual.comp D.Normal.subtypeL
  refine ContinuousLinearEquiv.ofBijective L ?_ ?_
  · apply LinearMap.ker_eq_bot'.2
    intro v hv
    have h : (v : E) ∈ D.Kernel ⊓ D.Kernelᗮ := ⟨hv,v.property⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h
    exact Subtype.ext h
  · apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨x,rfl⟩ := D.residual_surjective y
    let p := D.Kernel.orthogonalProjectionOnto x
    have h : x - (p : E) ∈ D.Normal :=
      Submodule.sub_starProjection_mem_orthogonal (K := D.Kernel) x
    refine ⟨⟨x - (p : E),h⟩, ?_⟩
    change D.residual (x - (p : E)) = D.residual x
    have zero : D.residual (p : E) = 0 := p.property
    rw [map_sub, zero, sub_zero]

omit [CompleteSpace G] in
theorem normalResidual_apply (v : D.Normal) : D.normalResidual v = D.residual (v : E) :=
  rfl

omit [CompleteSpace G] [CompleteSpace E] [CompleteSpace F] in
theorem mem_harmonic_iff {u : D.Kernel} :
    u ∈ D.Harmonic ↔ ∀ ξ, @inner 𝕜 E _ (D.gauge ξ) (u : E) = 0 := by
  constructor
  · intro h ξ
    exact h (D.gaugeInKernel ξ) ⟨ξ,rfl⟩
  · rintro h _ ⟨ξ,rfl⟩
    exact h ξ

set_option maxHeartbeats 800000 in
/-- Construct the local solution product directly from the bounded
gauge and residual derivatives. The two continuous linear isomorphisms
required by the inverse function theorem are obtained from the Hilbert
deformation complex. -/
theorem exists_solution_product_of_operators {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (act : G × E → E) (preSlice : D.Harmonic × D.Normal → E) (equations : E → F)
    (x : E) (origin : preSlice 0 = x)
    (atZero : equations x = 0)
    (equations_smooth : ContDiffAt 𝕜 n equations x)
    (equations_derivative : HasFDerivAt equations D.residual x)
    (slice_smooth : ContDiffAt 𝕜 n preSlice 0)
    (slice_derivative : HasFDerivAt preSlice (D.harmonicInclusion.coprod D.Normal.subtypeL) 0)
    (action_smooth : ContDiffAt 𝕜 n act (0,x))
    (action_derivative : HasFDerivAt act
      (D.gauge.coprod (ContinuousLinearMap.id 𝕜 E)) (0,x))
    (invariant : ∀ᶠ p : G × (D.Harmonic × D.Normal) in 𝓝 0,
      equations (act (p.1,preSlice p.2)) = 0 ↔ equations (preSlice p.2) = 0)
    (identity : ∀ᶠ p : D.Harmonic × D.Normal in 𝓝 0, act (0,preSlice p) = preSlice p) :
    Nonempty (SolutionProduct n act (fun y => equations y = 0) x D.harmonicInclusion) := by
  let args : G × (D.Harmonic × D.Normal) → G × E := fun p => (p.1, preSlice p.2)
  have args_at : args 0 = (0,x) := Prod.ext rfl origin
  have args_smooth : ContDiffAt 𝕜 n args 0 := contDiffAt_fst.prodMk
    (slice_smooth.comp (f := Prod.snd) (0 : G × (D.Harmonic × D.Normal)) contDiffAt_snd)
  have hact : ContDiffAt 𝕜 n act (args 0) := by rw [args_at]; exact action_smooth
  have chart_smooth : ContDiffAt 𝕜 n (fun p : G × (D.Harmonic × D.Normal) => act (p.1,preSlice p.2)) 0 :=
    hact.comp 0 args_smooth
  have argsD := (hasFDerivAt_fst (𝕜 := 𝕜)).prodMk
    (slice_derivative.comp (f := Prod.snd) (0 : G × (D.Harmonic × D.Normal)) hasFDerivAt_snd)
  have actionD : HasFDerivAt act (D.gauge.coprod (ContinuousLinearMap.id 𝕜 E)) (args 0) := by
    rw [args_at]
    exact action_derivative
  have chartD : HasFDerivAt (fun p => act (p.1,preSlice p.2)) D.coordinates.toContinuousLinearMap 0 := by
    refine (actionD.comp (f := args) 0 argsD).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change D.gauge p.1 + (D.harmonicInclusion p.2.1 + (p.2.2 : E)) = D.coordinates p
    rw [D.coordinates_apply, add_assoc]
  have resSmooth : ContDiffAt 𝕜 n (equations ∘ preSlice) 0 :=
    (origin ▸ equations_smooth : ContDiffAt 𝕜 n equations (preSlice 0)).comp 0 slice_smooth
  have resD : HasFDerivAt (equations ∘ preSlice)
      (D.normalResidual.toContinuousLinearMap.comp (ContinuousLinearMap.snd 𝕜 D.Harmonic D.Normal))
      0 := by
    have d : HasFDerivAt equations D.residual (preSlice 0) := by rw [origin]; exact equations_derivative
    refine (d.comp 0 slice_derivative).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change D.residual (D.harmonicInclusion p.1 + (p.2 : E)) = D.normalResidual p.2
    have zero : D.residual (D.harmonicInclusion p.1) = 0 := p.1.val.property
    rw [map_add, zero, zero_add, D.normalResidual_apply]
  have tangent :
      D.coordinates.toContinuousLinearMap.comp
        ((ContinuousLinearMap.inr 𝕜 G (D.Harmonic × D.Normal)).comp
          (ContinuousLinearMap.inl 𝕜 D.Harmonic D.Normal)) = D.harmonicInclusion := by
    ext u
    change D.coordinates (0,(u,0)) = D.harmonicInclusion u
    rw [D.coordinates_apply]
    simp
  have product := exists_solution_product hn act preSlice (fun y => equations y = 0)
    (equations ∘ preSlice) D.normalResidual (show equations (preSlice 0) = 0 from origin ▸ atZero)
    resSmooth resD D.coordinates chart_smooth chartD invariant identity
  have origin' : preSlice (0,0) = x := origin
  rwa [origin', tangent] at product

end HilbertDeformation

end NonlinearHodge.PaperGeometry.HitchinSlice
