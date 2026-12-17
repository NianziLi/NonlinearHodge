import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleSmoothFlat
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleTangentComplex

/-! # Smoothness of the Higgs field along real parameter families -/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2800000

attribute [local instance] Submersion.underlyingRealManifold

universe u

section Coordinates

variable {M : ComplexManifold.{u}}

local notation "IX" => 𝓘(ℝ,M.model)
local notation "JX" => 𝓘(ℂ,M.model)
local notation "TC" => (ModelWithCorners.tangent JX)

private theorem real_tangent_coord {y a : M.carrier}
    (hy : y ∈ (chartAt M.model a).source) (v : M.model) :
    tangentCoordChange IX y a y v = tangentCoordChange JX y a y v := by
  have hd := (mdifferentiable_chart (I := JX) a).mdifferentiableAt hy
  have he := (ChernConnection.mfderiv_real_of_holomorphic hd).mfderiv
  rw [mfderiv_chartAt_eq_tangentCoordChange hy, mfderiv_chartAt_eq_tangentCoordChange hy] at he
  rw [he]
  rfl

/-- A vector field holomorphic near a point has real smooth components
in the preferred real chart at that point. -/
private theorem hol_field_smooth_coord {a : M.carrier} {v : M.carrier → M.model}
    (hv : ∀ᶠ y in 𝓝 a, MDifferentiableAt JX TC
      (fun x => (⟨x,v x⟩ : TangentBundle JX M.carrier)) y) :
    ContMDiffAt IX IX ∞ (fun y => tangentCoordChange IX y a y (v y)) a := by
  have : CompleteSpace M.model := FiniteDimensional.completeSpace ℂ _
  let g := fun y => tangentCoordChange JX y a y (v y)
  let e := chartAt M.model a
  have ha : a ∈ e.source := mem_chart_source _ _
  have hg : ∀ᶠ y in 𝓝 a, MDifferentiableAt JX JX g y := by
    let τ := trivializationAt M.model (TangentSpace JX) a
    filter_upwards [hv,e.open_source.mem_nhds ha] with y hy h
    have hm : (⟨y,v y⟩ : TangentBundle JX M.carrier) ∈ τ.source := h
    have hτ := ((τ.contMDiffOn (IB := JX) (n := 1)).contMDiffAt
      (τ.open_source.mem_nhds hm)).mdifferentiableAt (by simp)
    exact (hτ.comp y hy).snd
  have hd : ∀ᶠ z in 𝓝 (e a), DifferentiableAt ℂ (g ∘ e.symm) z := by
    have near := e.continuousAt_symm (e.map_source ha)
    rw [ContinuousAt, e.left_inv ha] at near
    filter_upwards [near.eventually hg,e.open_target.mem_nhds (e.map_source ha)] with z hz ht
    exact mdifferentiableAt_iff_differentiableAt.mp
      (hz.comp z ((mdifferentiable_chart (I := JX) a).mdifferentiableAt_symm ht))
  have real : ContMDiffAt IX IX ∞ g a := by
    have h := MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt hd
    refine contMDiffAt_iff.mpr ⟨hg.self_of_nhds.continuousAt, ?_⟩
    simpa [e, mfld_simps] using h.contDiffWithinAt (s := Set.range IX)
  apply real.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds ha] with y hy
  exact real_tangent_coord hy (v y)

/-- A constant vector in a fixed tangent trivialization defines a
holomorphic field on the entire chart domain. -/
private theorem hol_frame (a : M.carrier) (v : M.model) :
    MDifferentiableOn JX TC
      (fun y : M.carrier => (⟨y, tangentCoordChange JX a y y v⟩ : TangentBundle JX M.carrier))
      (chartAt M.model a).source := by
  let e := trivializationAt M.model (TangentSpace JX) a
  let f : M.carrier → TangentBundle JX M.carrier :=
    fun y => ⟨y,tangentCoordChange JX a y y v⟩
  have h : Set.MapsTo f (chartAt M.model a).source e.source := by
    intro y hy
    exact e.mem_source.mpr hy
  have hd : ContMDiffOn JX TC 1 f (chartAt M.model a).source := by
    apply (e.contMDiffOn_iff h).mpr
    refine ⟨contMDiffOn_id, (contMDiffOn_const (c := v)).congr ?_⟩
    intro y hy
    have hya : y ∈ (extChartAt JX a).source := by simpa only [extChartAt_source] using hy
    have hyy := mem_extChartAt_source (I := JX) y
    change tangentCoordChange JX y a y (tangentCoordChange JX a y y v) = v
    rw [tangentCoordChange_comp ⟨⟨hya,hyy⟩,hya⟩, tangentCoordChange_self hya]
  exact hd.mdifferentiableOn (by simp)

end Coordinates

variable {S : ComplexManifold.{u}} (D : HiggsMorphisms.Object S)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "JB" => 𝓘(ℂ,S.model)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TB" => (ModelWithCorners.tangent IB)

/-- Evaluate the Higgs field on a fixed chart vector. -/
private theorem theta_column (x : D.total.carrier) (v : S.model) :
    ContMDiffAt IX IX ∞ (fun y => tangentCoordChange IX y x y
      (D.theta y (tangentCoordChange JB (D.projection x) (D.projection y) (D.projection y) v))) x := by
  let a := D.projection x
  let e := chartAt S.model a
  have h := D.holomorphic e.source e.open_source
    (fun s => tangentCoordChange JB a s s v) (hol_frame a v)
  have op := e.open_source.preimage D.projection.holomorphic.continuous
  have hx : x ∈ D.projection ⁻¹' e.source := mem_chart_source _ _
  apply hol_field_smooth_coord (M := D.total)
  filter_upwards [op.mem_nhds hx] with y hy
  exact h.mdifferentiableAt (op.mem_nhds hy)

/-- Smoothness of the Higgs operator on the pullback tangent bundle.
No descent atlas or projectability of the tangent family is required. -/
theorem theta_smooth_along {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] {p : P} {f : P → D.total.carrier}
    {u : ∀ t, TangentSpace IB (D.projection (f t))}
    (hf : ContMDiffAt I IX ∞ f p)
    (hu : ContMDiffAt I TB ∞
      (fun t => (⟨D.projection (f t),u t⟩ : TangentBundle IB S.carrier)) p) :
    ContMDiffAt I TX ∞
      (fun t => (⟨f t,D.theta (f t) (u t)⟩ : TangentBundle IX D.total.carrier)) p := by
  erw [tangent_smooth_along_iff] at hu ⊢
  refine ⟨hf, ?_⟩
  let q : P → S.carrier := fun t => D.projection (f t)
  let U := fun t => tangentCoordChange IB (q t) (q p) (q t) (u t)
  let L (t : P) : S.model →L[ℝ] D.total.model :=
    (tangentCoordChange IX (f t) (f p) (f t)).comp
      (((show S.model →L[ℂ] D.total.model from D.theta (f t)).restrictScalars ℝ).comp
        ((tangentCoordChange JB (q p) (q t) (q t)).restrictScalars ℝ))
  have column (v : S.model) : ContMDiffAt I IX ∞ (fun t => L t v) p :=
    (theta_column D (f p) v).comp p hf
  let b := Module.finBasis ℝ S.model
  have coeff (j : Fin (Module.finrank ℝ S.model)) :
      ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun t => b.coord j (U t)) p :=
    (b.coord j).toContinuousLinearMap.contMDiffAt.comp p hu.2
  have sm : ContMDiffAt I IX ∞ (fun t => ∑ j, b.coord j (U t) • L t (b j)) p :=
    ContMDiffAt.sum (fun j _ => (coeff j).smul (column (b j)))
  apply sm.congr_of_eventuallyEq
  have near : ∀ᶠ t in 𝓝 p, q t ∈ (chartAt S.model (q p)).source :=
    hu.1.continuousAt ((chartAt S.model (q p)).open_source.mem_nhds (mem_chart_source _ _))
  filter_upwards [near] with t ht
  have eval : (∑ j, b.coord j (U t) • L t (b j)) = L t (U t) := by
    simpa only [map_sum,map_smul] using! congrArg (L t) (b.sum_repr (U t))
  rw [eval]
  have hy : q t ∈ (extChartAt JB (q p)).source := by simpa only [extChartAt_source] using ht
  have hz := mem_extChartAt_source (I := JB) (q t)
  have inv : tangentCoordChange JB (q p) (q t) (q t) (U t) = u t := by
    unfold U
    erw [real_tangent_coord ht, tangentCoordChange_comp ⟨⟨hz,hy⟩,hz⟩, tangentCoordChange_self hz]
  change _ = tangentCoordChange IX (f t) (f p) (f t)
    (D.theta (f t) (tangentCoordChange JB (q p) (q t) (q t) (U t)))
  erw [inv]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
