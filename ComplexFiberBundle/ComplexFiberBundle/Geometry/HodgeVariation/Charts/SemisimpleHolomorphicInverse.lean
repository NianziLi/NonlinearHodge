import ComplexFiberBundle.Analysis.ComplexAnalysis.HolomorphicMapSmooth
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Global holomorphic inverses from bijective differentials

Local inverses from the complex inverse function theorem agree with the
set-theoretic inverse by injectivity. This gives analytic and underlying
real smooth equivalences without any continuity assumption on the inverse.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1700000

universe u

variable (M N : ComplexManifold.{u}) (F : M.carrier → N.carrier)

local notation "JM" => 𝓘(ℂ,M.model)
local notation "JN" => 𝓘(ℂ,N.model)

/-- Holomorphic maps of finite-dimensional complex manifolds are analytic. -/
theorem analytic_of_holomorphic (hol : MDifferentiable JM JN F) :
    ContMDiff JM JN ω F := by
  letI := NormedSpace.restrictScalars ℝ ℂ M.model
  letI := NormedSpace.restrictScalars ℝ ℂ N.model
  letI := FiniteDimensional.complete ℂ N.model
  let f : ComplexManifold.HolomorphicMap M N := ⟨F,hol⟩
  exact f.contMDiff_of_open_regularity fun _ _ hW hg =>
    (MultiComplexRegularity.differentiableOn_analyticOnNhd hW hg).contDiffOn hW.uniqueDiffOn

/-- Each coordinate inverse agrees locally with the inverse bijection. -/
theorem inverse_holomorphic_of_bijective_differential
    (bij : Function.Bijective F) (hol : MDifferentiable JM JN F)
    (dbij : ∀ x, Function.Bijective (mfderiv JM JN F x)) :
    MDifferentiable JN JM (Equiv.ofBijective F bij).symm := by
  intro y
  obtain ⟨x,rfl⟩ := bij.surjective y
  let a := chartAt M.model x
  let b := chartAt N.model (F x)
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : F x ∈ b.source := mem_chart_source _ _
  let g : M.model → N.model := b ∘ F ∘ a.symm
  have hg : ContDiffAt ℂ 1 g (a x) := by
    have h : ContMDiffAt JM JN 1 F x := (analytic_of_holomorphic M N F hol x).of_le le_top
    apply contDiffWithinAt_univ.mp
    simpa [g, a, b, writtenInExtChartAt, mfld_simps] using (contMDiffAt_iff.mp h).2
  let d : M.model →L[ℂ] N.model := mfderiv JM JN F x
  let de : M.model ≃L[ℂ] N.model :=
    (LinearEquiv.ofBijective d.toLinearMap (dbij x)).toContinuousLinearEquiv
  have hd : HasFDerivAt g (de : M.model →L[ℂ] N.model) (a x) := by
    simpa [g, a, b, writtenInExtChartAt, mfld_simps, de, d] using! (hol x).hasMFDerivAt.2
  obtain ⟨c,hc,eq,_,hi⟩ := Submersion.exists_biholomorphic_chart de hg hd
  have center : c (a x) = b (F x) := by
    rw [congrFun eq (a x)]
    change b (F (a.symm (a x))) = b (F x)
    rw [a.left_inv ax]
  have htarget : b (F x) ∈ c.target := center ▸ c.map_source hc
  have point : c.symm (b (F x)) = a x := by rw [← center, c.left_inv hc]
  let G : N.carrier → M.carrier := a.symm ∘ c.symm ∘ b
  have hG : MDifferentiableAt JN JM G (F x) := by
    have db := (mdifferentiable_chart (I := JN) (F x)).mdifferentiableAt bx
    have dc := (mdifferentiableAt_iff_differentiableAt.mpr (hi _ htarget)).comp (F x) db
    have da := (mdifferentiable_chart (I := JM) x).mdifferentiableAt_symm (a.map_source ax)
    exact da.comp_of_eq _ dc point
  have hGx : G (F x) = x := by
    change a.symm (c.symm (b (F x))) = x
    rw [point, a.left_inv ax]
  have hnear : ∀ᶠ z in 𝓝 (F x), F (G z) ∈ b.source :=
    (hol.continuous.continuousAt.comp hG.continuousAt).eventually_mem
      (b.open_source.mem_nhds (by rw [Function.comp_apply, hGx]; exact bx))
  apply hG.congr_of_eventuallyEq
  filter_upwards [hnear, b.open_source.mem_nhds bx,
    (b.continuousAt bx).eventually_mem (c.open_target.mem_nhds htarget)] with z hz hb ht
  apply bij.injective
  have h₁ : F ((Equiv.ofBijective F bij).symm z) = z :=
    (Equiv.ofBijective F bij).apply_symm_apply z
  rw [h₁]
  apply b.injOn hb hz
  change b z = g (c.symm (b z))
  rw [← eq, c.right_inv ht]

/-- The analytic equivalence with forward map definitionally equal to F. -/
def biholomorphOfBijectiveDifferential
    (bij : Function.Bijective F) (hol : MDifferentiable JM JN F)
    (dbij : ∀ x, Function.Bijective (mfderiv JM JN F x)) :
    Diffeomorph JM JN M.carrier N.carrier ω where
  toEquiv := Equiv.ofBijective F bij
  contMDiff_toFun := analytic_of_holomorphic M N F hol
  contMDiff_invFun := analytic_of_holomorphic N M _
    (inverse_holomorphic_of_bijective_differential M N F bij hol dbij)

attribute [local instance] Submersion.underlyingRealManifold

/-- Restrict the complex chart derivatives to real scalars. -/
theorem smooth_real_of_holomorphic (hol : MDifferentiable JM JN F) :
    ContMDiff 𝓘(ℝ,M.model) 𝓘(ℝ,N.model) ∞ F := by
  intro x
  have h : ContMDiffAt JM JN ∞ F x := (analytic_of_holomorphic M N F hol x).of_le le_top
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

/-- The same bijection as a smooth real diffeomorphism. -/
def realDiffeomorphOfBijectiveDifferential
    (bij : Function.Bijective F) (hol : MDifferentiable JM JN F)
    (dbij : ∀ x, Function.Bijective (mfderiv JM JN F x)) :
    Diffeomorph 𝓘(ℝ,M.model) 𝓘(ℝ,N.model) M.carrier N.carrier ∞ where
  toEquiv := Equiv.ofBijective F bij
  contMDiff_toFun := smooth_real_of_holomorphic M N F hol
  contMDiff_invFun := smooth_real_of_holomorphic N M _
    (inverse_holomorphic_of_bijective_differential M N F bij hol dbij)

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
