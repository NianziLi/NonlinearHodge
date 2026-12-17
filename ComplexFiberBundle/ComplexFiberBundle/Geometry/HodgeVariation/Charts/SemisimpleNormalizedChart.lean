import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSmoothReconstruction

/-! # Normalizing a local chart for an almost complex structure

When a smooth chart makes the structure constant, its differential at
one point identifies that constant with the structure at the center.
A fixed real linear coordinate change then gives the standard complex
structure throughout a smaller chart.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2200000

variable (M : ComplexManifold) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "I" => 𝓘(ℝ,M.model)
local notation "IV" => 𝓘(ℝ,V)

/-- Postcompose the given chart with the inverse differential at the
center followed by the prescribed linear identification there. -/
theorem exists_normalized_chart (e : OpenPartialHomeomorph M.carrier V)
    (x : M.carrier) (s : Set M.carrier) (B : M.model ≃ₗ[ℝ] M.model)
    (J : V →ₗ[ℝ] V) (K : M.carrier → M.model →ₗ[ℝ] M.model)
    (hx : x ∈ e.source) (hs : s ∈ 𝓝 x)
    (forward : ∀ y ∈ e.source, ContMDiffAt I IV ∞ e y)
    (inverse : ∀ z ∈ e.target, ContMDiffAt IV I ∞ e.symm z)
    (inter : ∀ y ∈ e.source, y ∈ s → ∀ v : M.model,
      mfderiv I IV e y (K y v) = J (mfderiv I IV e y v))
    (hb : ∀ v, B (K x v) = Complex.I • B v) :
    ∃ c : OpenPartialHomeomorph M.carrier M.model, x ∈ c.source ∧
      (∀ y ∈ c.source, ContMDiffAt I I ∞ c y) ∧
      (∀ z ∈ c.target, ContMDiffAt I I ∞ c.symm z) ∧
      ∀ y ∈ c.source, ∀ v : M.model, mfderiv I I c y (K y v) =
        Complex.I • (show M.model from mfderiv I I c y v) := by
  letI : FiniteDimensional ℝ M.model := FiniteDimensional.trans ℝ ℂ _
  have he : e.MDifferentiable I IV :=
    ⟨fun y hy => ((forward y hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
     fun z hz => ((inverse z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  let d : M.model ≃L[ℝ] V := he.mfderiv hx
  let L := d.symm.trans B.toContinuousLinearEquiv
  have commute (z : V) : L (J z) = Complex.I • L z := by
    obtain ⟨v, rfl⟩ := d.surjective z
    have h : d (K x v) = J (d v) := inter x hx (mem_of_mem_nhds hs) v
    change B (d.symm (J (d v))) = Complex.I • B (d.symm (d v))
    rw [← h, d.symm_apply_apply, d.symm_apply_apply, hb]
  have hL (z : V) : ContMDiffAt IV I ∞ L z :=
    contMDiffAt_iff_contDiffAt.mpr L.contDiff.contDiffAt
  have hL' (z : M.model) : ContMDiffAt I IV ∞ L.symm z :=
    contMDiffAt_iff_contDiffAt.mpr L.symm.contDiff.contDiffAt
  refine ⟨(e.restr s).transHomeomorph L.toHomeomorph, ?_, ?_, ?_, ?_⟩
  · exact ⟨hx, mem_interior_iff_mem_nhds.mpr hs⟩
  · intro y hy
    exact (hL (e y)).comp y (forward y hy.1)
  · intro z hz
    exact (inverse (L.symm z) hz.1).comp z (hL' z)
  · intro y hy v
    have dc (w : M.model) : mfderiv I I (L ∘ e) y w = L (mfderiv I IV e y w) := by
      rw [mfderiv_comp y ((hL _).mdifferentiableAt (by simp))
        (he.mdifferentiableAt hy.1), mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
      rfl
    change mfderiv I I (L ∘ e) y (K y v) = Complex.I •
      (show M.model from mfderiv I I (L ∘ e) y v)
    erw [dc, dc, inter y hy.1 (interior_subset hy.2), commute]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
