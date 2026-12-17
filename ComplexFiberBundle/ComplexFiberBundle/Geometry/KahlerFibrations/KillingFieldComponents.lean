import ComplexFiberBundle.Geometry.KahlerFibrations.KillingJetUniqueness
import ComplexFiberBundle.Geometry.Twisting.ConjugateHamiltonianFields
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section

open Set Filter ChartedSpace IsManifold
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.VariationNonabelianHodgeStructure.Lemma66

namespace ComplexFiberBundle.Geometry.KahlerFibrations

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, Proposition 4.10 and the definition
of infinitesimal Kähler automorphisms immediately preceding it.
We use the preferred holomorphic tangent coordinates of Lemma66.
The real tangent representative of a (1,0) field u is u plus its
conjugate, so the imported Killing predicate is precisely the required
real metric Lie derivative equation. -/

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) ∞ Y]

private theorem change_differentiable (a b x : Y)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    DifferentiableAt ℂ (fun z => chartAt E b ((chartAt E a).symm z))
      (chartAt E a x) := by
  let e := chartAt E a
  let f := chartAt E b
  have he : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e.symm e.target := by
    apply contMDiffOn_chart_symm <;> apply chart_mem_atlas
  have hf : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f f.source := by
    apply contMDiffOn_chart <;> apply chart_mem_atlas
  have hm : e.symm (e x) ∈ f.source := by
    rw [e.left_inv ha]
    exact hb
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun z => f (e.symm z)) (e x) :=
    (hf.contMDiffAt (f.open_source.mem_nhds hm)).comp (e x)
      (he.contMDiffAt (e.open_target.mem_nhds (e.map_source ha)))
  exact (contMDiffAt_iff_contDiffAt.mp hc).differentiableAt (by simp)

private theorem toChart_self (a : Y) :
    toChart (E := E) a a = ContinuousLinearMap.id ℂ E := by
  let e := chartAt E a
  have ha : a ∈ e.source := mem_chart_source E a
  have he : (fun z => e (e.symm z)) =ᶠ[𝓝 (e a)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source ha)] with z hz
    exact e.right_inv hz
  unfold toChart
  rw [he.fderiv_eq, fderiv_id]

/-- Invertibility of the differential of the holomorphic change of frame. -/
private theorem toChart_injective (a x : Y) (ha : x ∈ (chartAt E a).source) :
    Function.Injective (toChart (E := E) a x) := by
  let e := chartAt E x
  let f := chartAt E a
  let F := fun z => f (e.symm z)
  let H := fun z => e (f.symm z)
  have hx : x ∈ e.source := mem_chart_source E x
  have hm := e.map_source hx
  have hF : DifferentiableAt ℂ F (e x) := change_differentiable x a x hx ha
  have hH : DifferentiableAt ℂ H (F (e x)) := by
    have he : F (e x) = f x := congrArg (fun y => f y) (e.left_inv hx)
    rw [he]
    exact change_differentiable a x x ha hx
  have hs : e.symm (e x) ∈ f.source := by
    rw [e.left_inv hx]
    exact ha
  have hc : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ f.source :=
    (e.symm.continuousAt hm).tendsto (f.open_source.mem_nhds hs)
  have he : H ∘ F =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds hm, hc] with z hz hz'
    change e (f.symm (f (e.symm z))) = z
    rw [f.left_inv hz', e.right_inv hz]
  have hinv : (fderiv ℂ H (F (e x))).comp (fderiv ℂ F (e x)) =
      ContinuousLinearMap.id ℂ E := by
    rw [← (hH.hasFDerivAt.comp (e x) hF.hasFDerivAt).fderiv,
      he.fderiv_eq, fderiv_id]
  have hl : Function.LeftInverse (fderiv ℂ H (F (e x))) (toChart (E := E) a x) := by
    intro u
    exact congrArg (fun L : E →L[ℂ] E => L u) hinv
  exact hl.injective

theorem vectorIn_center (v : Y → E) (a : Y) :
    vectorIn v a (chartAt E a a) = v a := by
  simp only [vectorIn, (chartAt E a).left_inv (mem_chart_source E a),
    toChart_self, ContinuousLinearMap.id_apply]

private def metricCoeffs (G : Kahler E Y) (a : Y) (z : E) : RealPairing E :=
  let L := (fromChart a z).restrictScalars ℝ
  (((G.g ((chartAt E a).symm z)).comp L).flip.comp L).flip

private theorem metric_center (G : Kahler E Y) (a : Y) (u w : E) :
    metricCoeffs G a (chartAt E a a) u w = G.g a u w := by
  have h : fromChart a (chartAt E a a) = ContinuousLinearMap.id ℂ E := by
    unfold fromChart
    rw [(chartAt E a).left_inv (mem_chart_source E a)]
    exact toChart_self a
  change G.g ((chartAt E a).symm (chartAt E a a))
    (fromChart a (chartAt E a a) u) (fromChart a (chartAt E a a) w) = _
  simp only [h, (chartAt E a).left_inv (mem_chart_source E a),
    ContinuousLinearMap.id_apply]

theorem holomorphicField_smooth {v : Y → E} (hv : HolomorphicField v) (a : Y) :
    ContDiffOn ℝ ∞ (vectorIn v a) (chartAt E a).target := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hc : ContDiffOn ℂ ∞ (vectorIn v a) (chartAt E a).target :=
    differentiableOn_contDiffOn_complex (chartAt E a).open_target (hv a)
  first
  | exact hc.restrict_scalars ℝ
  | exact hc.restrictScalars ℝ

private theorem real_diff {v : Y → E} (hv : HolomorphicField v) (a : Y)
    (z : E) (hz : z ∈ (chartAt E a).target) :
    DifferentiableAt ℝ (vectorIn v a) z :=
  (((hv a).differentiableAt ((chartAt E a).open_target.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ).differentiableAt

private theorem read_zero (a : Y) : vectorIn (0 : Y → E) a = 0 := by
  funext z
  exact map_zero (toChart (E := E) a ((chartAt E a).symm z))

private theorem read_add (v w : Y → E) (a : Y) :
    vectorIn (v + w) a = vectorIn v a + vectorIn w a := by
  funext z
  let x := (chartAt E a).symm z
  exact map_add (toChart (E := E) a x) (v x) (w x)

private theorem read_smul (r : ℝ) (v : Y → E) (a : Y) :
    vectorIn (r • v) a = r • vectorIn v a := by
  funext z
  let x := (chartAt E a).symm z
  exact map_smul ((toChart (E := E) a x).restrictScalars ℝ) r (v x)

private theorem jet_add {v w : Y → E} (hv : HolomorphicField v)
    (hw : HolomorphicField w) (a : Y) (z : E) (hz : z ∈ (chartAt E a).target) :
    fieldJet (vectorIn (v + w) a) z =
      fieldJet (vectorIn v a) z + fieldJet (vectorIn w a) z := by
  unfold fieldJet
  rw [read_add]
  apply Prod.ext
  · rfl
  · exact ((real_diff hv a z hz).hasFDerivAt.add
      (real_diff hw a z hz).hasFDerivAt).fderiv

private theorem jet_smul (r : ℝ) {v : Y → E} (hv : HolomorphicField v)
    (a : Y) (z : E) (hz : z ∈ (chartAt E a).target) :
    fieldJet (vectorIn (r • v) a) z = r • fieldJet (vectorIn v a) z := by
  unfold fieldJet
  rw [read_smul]
  apply Prod.ext
  · rfl
  · exact ((real_diff hv a z hz).hasFDerivAt.const_smul r).fderiv

/-- The full real space of holomorphic infinitesimal isometries.
No directness condition on its complexification is imposed. -/
def kahlerKillingFields (G : Kahler E Y) : Submodule ℝ (Y → E) where
  carrier := {v | HolomorphicField v ∧ Killing G.g v}
  zero_mem' := by
    change HolomorphicField (0 : Y → E) ∧ Killing G.g (0 : Y → E)
    constructor
    · intro a
      rw [read_zero]
      intro z hz
      exact (differentiableAt_const (0 : E)).differentiableWithinAt
    · intro a z hz u w
      change killingTest (metricCoeffs G a) u w z
        (fieldJet (vectorIn (0 : Y → E) a) z) = 0
      have he : fieldJet (vectorIn (0 : Y → E) a) z = 0 := by
        rw [read_zero]
        apply Prod.ext
        · rfl
        · change fderiv ℝ (fun _ : E => (0 : E)) z = 0
          simp
      rw [he, map_zero]
  add_mem' := by
    intro v w hv hw
    change HolomorphicField v ∧ Killing G.g v at hv
    change HolomorphicField w ∧ Killing G.g w at hw
    change HolomorphicField (v + w) ∧ Killing G.g (v + w)
    constructor
    · intro a
      rw [read_add]
      exact (hv.1 a).add (hw.1 a)
    · intro a z hz u t
      have e₁ : killingTest (metricCoeffs G a) u t z (fieldJet (vectorIn v a) z) = 0 :=
        hv.2 a z hz u t
      have e₂ : killingTest (metricCoeffs G a) u t z (fieldJet (vectorIn w a) z) = 0 :=
        hw.2 a z hz u t
      change killingTest (metricCoeffs G a) u t z (fieldJet (vectorIn (v + w) a) z) = 0
      rw [jet_add hv.1 hw.1 a z hz, map_add, e₁, e₂, zero_add]
  smul_mem' := by
    intro r v hv
    change HolomorphicField v ∧ Killing G.g v at hv
    change HolomorphicField (r • v) ∧ Killing G.g (r • v)
    constructor
    · intro a
      rw [read_smul]
      have he : r • vectorIn v a = (r : ℂ) • vectorIn v a := by
        funext z
        exact (IsScalarTower.algebraMap_smul ℂ r (vectorIn v a z)).symm
      rw [he]
      exact (hv.1 a).const_smul (r : ℂ)
    · intro a z hz u w
      have e : killingTest (metricCoeffs G a) u w z (fieldJet (vectorIn v a) z) = 0 :=
        hv.2 a z hz u w
      change killingTest (metricCoeffs G a) u w z (fieldJet (vectorIn (r • v) a) z) = 0
      rw [jet_smul r hv.1 a z hz, map_smul, e, smul_zero]

theorem kahlerKilling_spec {G : Kahler E Y} (v : kahlerKillingFields G) :
    HolomorphicField v.val ∧ Killing G.g v.val := v.property

/-- The ordinary first jet in the preferred chart at a. -/
def killingJetAt (G : Kahler E Y) (a : Y) :
    kahlerKillingFields G →ₗ[ℝ] KillingJet E where
  toFun v := fieldJet (vectorIn v.val a) (chartAt E a a)
  map_add' v w := jet_add (kahlerKilling_spec v).1 (kahlerKilling_spec w).1
    a (chartAt E a a) ((chartAt E a).map_source (mem_chart_source E a))
  map_smul' r v := jet_smul r (kahlerKilling_spec v).1 a (chartAt E a a)
    ((chartAt E a).map_source (mem_chart_source E a))

private theorem zero_near {G : Kahler E Y} (a : Y) (v : kahlerKillingFields G)
    (h0 : killingJetAt G a v = 0) : ∀ᶠ y in 𝓝 a, v.val y = 0 := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let e := chartAt E a
  have ha : a ∈ e.source := mem_chart_source E a
  have hs : ∀ u w, metricCoeffs G a (e a) u w = metricCoeffs G a (e a) w u := by
    intro u w
    simpa only [e, metric_center] using G.symmetric a u w
  have hp : ∀ u, u ≠ 0 → 0 < metricCoeffs G a (e a) u u := by
    intro u hu
    simpa only [e, metric_center] using G.positive a u hu
  have h := killingField_zero_near (metricCoeffs G a) (vectorIn v.val a)
    e.open_target (e.map_source ha) hs hp (G.smooth a)
    (holomorphicField_smooth (kahlerKilling_spec v).1 a) ((kahlerKilling_spec v).2 a) h0
  filter_upwards [e.open_source.mem_nhds ha, (e.continuousAt ha).tendsto.eventually h]
    with y hy hy'
  change toChart (E := E) a (e.symm (e y)) (v.val (e.symm (e y))) = 0 at hy'
  rw [e.left_inv hy] at hy'
  exact toChart_injective a y hy (hy'.trans (map_zero (toChart (E := E) a y)).symm)

private theorem zero_germ_clopen {G : Kahler E Y} (v : kahlerKillingFields G) :
    IsClopen {a : Y | ∀ᶠ y in 𝓝 a, v.val y = 0} := by
  let Z := {a : Y | ∀ᶠ y in 𝓝 a, v.val y = 0}
  have ho : IsOpen Z := by
    have he : Z = interior {y | v.val y = 0} := by
      ext a
      exact mem_interior_iff_mem_nhds.symm
    rw [he]
    exact isOpen_interior
  have hc : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    let e := chartAt E a
    have hx : a ∈ e.source := mem_chart_source E a
    have hn : fieldJet (vectorIn v.val a) (e a) ≠ 0 := fun h => ha (zero_near a v h)
    have hsm := (holomorphicField_smooth (kahlerKilling_spec v).1 a).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
    have hd : ContDiffAt ℝ 1 (fderiv ℝ (vectorIn v.val a)) (e a) :=
      hsm.fderiv_right (by simp)
    have hj : ContinuousAt (fieldJet (vectorIn v.val a)) (e a) :=
      hsm.continuousAt.prodMk hd.continuousAt
    have hne : ({0}ᶜ : Set (KillingJet E)) ∈ 𝓝 (fieldJet (vectorIn v.val a) (e a)) :=
      isClosed_singleton.isOpen_compl.mem_nhds hn
    have ht : ∀ᶠ y in 𝓝 a, fieldJet (vectorIn v.val a) (e y) ≠ 0 :=
      (e.continuousAt hx).tendsto (hj.tendsto hne)
    filter_upwards [e.open_source.mem_nhds hx, ht] with y hy hy'
    intro hyZ
    have hcur : ∀ᶠ t in 𝓝 (e.symm (e y)), v.val t = 0 := by
      rw [e.left_inv hy]
      exact hyZ
    have heq : vectorIn v.val a =ᶠ[𝓝 (e y)] (fun _ => (0 : E)) := by
      filter_upwards [(e.symm.continuousAt (e.map_source hy)).tendsto.eventually hcur]
        with z hz
      change toChart (E := E) a (e.symm z) (v.val (e.symm z)) = 0
      rw [hz, map_zero]
    apply hy'
    apply Prod.ext
    · exact heq.eq_of_nhds
    · change fderiv ℝ (vectorIn v.val a) (e y) = 0
      rw [heq.fderiv_eq]
      simp
  change IsClopen Z
  constructor <;> assumption

/-- First-jet uniqueness on the entire connected component, allowing
arbitrarily many components of the original manifold. -/
theorem zero_on_component_of_killingJet {G : Kahler E Y} (a : Y)
    (v : kahlerKillingFields G) (h : killingJetAt G a v = 0) :
    ∀ y ∈ connectedComponent a, v.val y = 0 := by
  let Z := {x : Y | ∀ᶠ y in 𝓝 x, v.val y = 0}
  have hZ : IsClopen Z := zero_germ_clopen v
  have ha : a ∈ Z := zero_near a v h
  intro y hy
  have hyZ : y ∈ Z := by
    by_contra hn
    have hp : IsPreconnected (connectedComponent a) := isPreconnected_connectedComponent
    have cover : connectedComponent a ⊆ Z ∪ Zᶜ := fun z _ => Classical.em (z ∈ Z)
    have he := hp Z Zᶜ hZ.isOpen hZ.isClosed.isOpen_compl cover
      ⟨a, mem_connectedComponent, ha⟩ ⟨y, hy, hn⟩
    simpa [Set.inter_assoc] using he
  exact (show ∀ᶠ z in 𝓝 y, v.val z = 0 from hyZ).self_of_nhds

end ComplexFiberBundle.Geometry.KahlerFibrations

end
