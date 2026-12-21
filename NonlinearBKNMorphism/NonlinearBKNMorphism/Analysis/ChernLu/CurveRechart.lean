import NonlinearBKNMorphism.Analysis.ChernLu.CurveIntegral

/-!
# Scalar charts for an abstract complex line

This extends the chart construction in RechartManifold to models
and carriers in arbitrary universes. We compute the real differential
and the inverse chart differentials for the volume comparison.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Complex Filter Set Bochner Coupling.Global Subfibrations
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]

namespace ScalarModel

variable (S) (e : ℂ ≃L[ℂ] B)

omit [FiniteDimensional ℂ B] in
theorem exists_scalar_model :
    ∃ (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ,ℂ) 1 S), ∀ i : S,
      chartAt ℂ i = (chartAt B i).trans e.symm.toHomeomorph.toOpenPartialHomeomorph := by
  let A : ChartedSpace ℂ S := {
    atlas := (fun c : OpenPartialHomeomorph S B => c.trans
      e.symm.toHomeomorph.toOpenPartialHomeomorph) '' atlas B S
    chartAt x := (chartAt B x).trans e.symm.toHomeomorph.toOpenPartialHomeomorph
    mem_chart_source x := ⟨mem_chart_source B x, Set.mem_univ _⟩
    chart_mem_atlas x := ⟨chartAt B x,chart_mem_atlas B x,rfl⟩ }
  refine ⟨A,?_,fun _ => rfl⟩
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  have hs := (StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,B)) ha hb).1
  apply e.symm.contDiff.comp_contDiffOn ((show ContDiffOn ℂ 1
    (b ∘ a.symm) _ from hs).comp e.contDiff.contDiffOn ?_)
  rintro x ⟨hx,_⟩
  exact ⟨⟨hx.1.2,hx.2.1⟩,mem_range_self (e x)⟩

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]

def Compatible : Prop := ∀ i : S,
  chartAt ℂ i = (chartAt B i).trans e.symm.toHomeomorph.toOpenPartialHomeomorph

variable {S e} (C : Compatible S e)
include C

local notation "c" => chartAt ℂ
local notation "d" => chartAt B

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem Compatible.source (i : S) : (c i).source = (d i).source := by
  rw [C i]
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem Compatible.value (i x : S) : e (c i x) = d i x := by
  rw [C i]
  exact e.apply_symm_apply _

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem Compatible.inverse (i : S) (z : ℂ) : (c i).symm z = (d i).symm (e z) := by
  rw [C i]
  rfl

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
private theorem Compatible.in_coordinates (x : S) :
    d x ∘ (c x).symm =ᶠ[𝓝 (c x x)] e := by
  filter_upwards [in_target x] with z hz
  rw [Function.comp_apply, ← C.value, (c x).right_inv hz]

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem Compatible.smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,B) ∞ (id : S → S) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id,?_⟩
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  exact (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.congr_of_eventuallyEq
    (C.in_coordinates x)

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem Compatible.jac (x : S) (v : ℂ) : D ℂ B (id : S → S) x v = e v := by
  unfold D mfderiv
  rw [ite_eq_left ((C.smooth x).mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  change fderiv ℝ (d x ∘ (c x).symm) (c x x) v = _
  rw [(C.in_coordinates x).fderiv_eq (𝕜 := ℝ)]
  exact DFunLike.congr_fun (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.fderiv v

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem Compatible.hol : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,B) (id : S → S) := by
  intro x
  refine (mdifferentiableAt_iff _ _).mpr ⟨continuousAt_id,?_⟩
  rw [modelWithCornersSelf_coe,range_id,differentiableWithinAt_univ]
  exact e.differentiableAt.congr_of_eventuallyEq (C.in_coordinates x)

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem Compatible.complex_jac (x : S) (v : ℂ) :
    (show B from mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,B) (id : S → S) x v) = e v := by
  unfold mfderiv
  rw [ite_eq_left (C.hol x),modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  change fderiv ℂ (d x ∘ (c x).symm) (c x x) v = _
  rw [(C.in_coordinates x).fderiv_eq (𝕜 := ℂ), e.hasFDerivAt.fderiv]
  rfl

omit [FiniteDimensional ℂ B] in
theorem Compatible.inverse_jac (i : S) {z : ℂ} (hz : z ∈ (c i).target) (v : ℂ) :
    e (backD i z v) = backD i (e z) (e v) := by
  have hz' : e z ∈ (d i).target := by rw [C i] at hz; exact hz.2
  have hp := mfderiv_comp z (C.hol _) (symm_hol i hz)
  have he : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,B) e z :=
    mdifferentiableAt_iff_differentiableAt.mpr e.differentiableAt
  have hq := mfderiv_comp z (symm_hol i hz') he
  have ha : (id : S → S) ∘ (c i).symm = (d i).symm ∘ e := funext (C.inverse i)
  rw [ha] at hp
  rw [mfderiv_eq_fderiv, e.hasFDerivAt.fderiv] at hq
  exact (C.complex_jac _ _).symm.trans (DFunLike.congr_fun (hp.symm.trans hq) v)

variable (Ω : Subfibrations.TwoForm B S) (hΩ : Hermitian (baseComplex B S) Ω)
include hΩ

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem Compatible.hermitian :
    Hermitian (baseComplex ℂ S) (pullTwo ℂ id Ω) := by
  have h : PseudoHolomorphic (baseComplex ℂ S) (baseComplex B S) id := by
    intro x v
    change ℂ at v
    change D ℂ B (id : S → S) x (I • v) =
      I • D ℂ B (id : S → S) x v
    rw [C.jac,C.jac,map_smul]
  refine ⟨SmoothTwo.pull C.smooth hΩ.1, TypeEleven.pull h hΩ.2.1, ?_⟩
  rintro ⟨x,v⟩ hv
  change ℂ at v
  rw [diagonal_pull h]
  exact hΩ.2.2 _ (show D ℂ B (id : S → S) x v ≠ 0 by
    rw [C.jac]
    exact e.map_ne_zero_iff.mpr hv)

end ScalarModel
end NonlinearBKNMorphism.ChernLu.Normal.Curve
