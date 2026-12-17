import ComplexFiberBundle.Geometry.Mabuchi.PullbackFiniteObservationCharts
import ComplexFiberBundle.Geometry.Mabuchi.KahlerOrbitAndClass
import ComplexFiberBundle.Geometry.Mabuchi.ProperKahlerPullback
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Pointwise
import ComplexFiberBundle.Geometry.Mabuchi.SmallAutomorphismsYieldGroupFlow
import ComplexFiberBundle.Geometry.Mabuchi.KahlerProbeLimits

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization
open ComplexFiberBundle.Geometry.Mabuchi.ScalarJets
open ComplexFiberBundle.Geometry.Mabuchi.KahlerTests

namespace ComplexFiberBundle.Geometry.Mabuchi

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {w₀ : Y → Bil E}

/-- On every nonempty test compactum the defining supremum is a maximum
of actual chart jet distances. The zero extension has disappeared. -/
private lemma probeMax (q : ↥(H0 w₀)) (p : Probe E Y) (hne : p.K.Nonempty) :
    let d := fun z => dist (iteratedFDeriv ℝ p.n (coeff q.val p.a p.u p.v) z)
      (iteratedFDeriv ℝ p.n p.center z)
    ∃ z ∈ p.K, probeValue q.val p = d z ∧ ∀ t ∈ p.K, d t ≤ probeValue q.val p := by
  let f := coeff q.val p.a p.u p.v
  let d := fun z => dist (iteratedFDeriv ℝ p.n f z) (iteratedFDeriv ℝ p.n p.center z)
  let e := fun x => coefficient q.val p.a p.u p.v x - p.center x
  have hs (z : E) (hz : z ∈ (chartAt E p.a).target) : ContDiffAt ℝ ∞ f z :=
    coeffSmooth q p.a p.u p.v hz
  have hd : ContinuousOn d p.K := by
    intro z hz
    have cont : ContinuousAt d z := ((smoothJet (hs z (p.inside hz)) p.n).continuousAt.dist
      (smoothJet (p.smooth z (p.inside hz)) p.n).continuousAt)
    exact cont.continuousWithinAt
  have he (z : E) (hz : z ∈ p.K) : ‖iteratedFDeriv ℝ p.n e z‖ = d z := by
    have hU := (chartAt E p.a).open_target.mem_nhds (p.inside hz)
    have hg : e =ᶠ[𝓝 z] (fun x => f x - p.center x) := by
      filter_upwards [hU] with y hy
      simp only [e, coefficient, ite_eq_left hy, f, coeff]
    have hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y := mem_of_superset hU hs
    have hc : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ p.center y := mem_of_superset hU p.smooth
    unfold d
    rw [(hg.iteratedFDeriv ℝ p.n).self_of_nhds, jetSub hf hc, dist_eq_norm]
  obtain ⟨z,hz,hm⟩ := p.compact.exists_isMaxOn hne hd
  have hmax : IsGreatest ((fun t => ‖iteratedFDeriv ℝ p.n e t‖) '' p.K) (d z) := by
    refine ⟨⟨z,hz,he z hz⟩, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (he t ht).le.trans (hm ht)
  have hv : probeValue q.val p = d z := hmax.csSup_eq
  exact ⟨z,hz,hv,fun _ ht => (hm ht).trans hv.ge⟩

/-- The topology on H₀ agrees in both directions, for arbitrary filters,
with uniform convergence on chart compacta of all orders of all scalar
tensor coefficients. No countability or sequentiality assumption is used. -/
theorem smoothTopology_tendsto_iff {ι : Type*} (l : Filter ι)
    (f : ι → ↥(H0 w₀)) (η : ↥(H0 w₀)) :
    letI : TopologicalSpace ↥(H0 w₀) := smoothTopology (H0 w₀)
    Tendsto f l (𝓝 η) ↔ ∀ (a : Y) (K : Set E), IsCompact K →
      K ⊆ (chartAt E a).target → ∀ (u v : E) (n : ℕ),
        TendstoUniformlyOn (fun i => iteratedFDeriv ℝ n (coeff (f i).val a u v))
          (iteratedFDeriv ℝ n (coeff η.val a u v)) l K := by
  let : TopologicalSpace ↥(H0 w₀) := smoothTopology (H0 w₀)
  let P := fun q : ↥(H0 w₀) => probeValue q.val
  have hP : Topology.IsInducing P := ⟨rfl⟩
  rw [hP.tendsto_nhds_iff, tendsto_pi_nhds]
  constructor
  · intro h a K hc hi u v n
    let p := centred η a K hc hi u v n
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (h p) ε hε] with i hi' z hz
    have hn : p.K.Nonempty := ⟨z,hz⟩
    obtain ⟨_,_,he,_⟩ := probeMax η p hn
    have hzero : probeValue η.val p = 0 := he.trans (dist_self _)
    have heps : dist (probeValue (f i).val p) (probeValue η.val p) < ε := hi'
    rw [hzero, Real.dist_eq, sub_zero] at heps
    obtain ⟨_,_,_,hb⟩ := probeMax (f i) p hn
    rw [dist_comm]
    exact (hb z hz).trans_lt ((le_abs_self _).trans_lt heps)
  · intro h p
    rcases Set.eq_empty_or_nonempty p.K with hem | hn
    · have he (q : ↥(H0 w₀)) : P q p = sSup (∅ : Set ℝ) := by
        simp [P, probeValue, hem]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        (he η).trans (he (f i)).symm)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (h p.a p.K p.compact p.inside p.u p.v p.n) ε hε] with i hi
    obtain ⟨x,hx,hx',hxb⟩ := probeMax (f i) p hn
    obtain ⟨y,hy,hy',hyb⟩ := probeMax η p hn
    change dist (probeValue (f i).val p) (probeValue η.val p) < ε
    rw [Real.dist_eq,abs_sub_lt_iff]
    constructor
    · rw [hx',sub_lt_iff_lt_add]
      exact (dist_triangle _ _ _).trans_lt
        (add_lt_add_of_lt_of_le ((dist_comm _ _).trans_lt (hi x hx)) (hyb x hx))
    · rw [hy',sub_lt_iff_lt_add]
      exact (dist_triangle _ _ _).trans_lt
        (add_lt_add_of_lt_of_le (hi y hy) (hxb y hy))

omit [NormedSpace ℂ E] in
/-- The imported closedness equation is the signed coordinate
exterior derivative on three constant vector fields. -/
theorem closedAt_iff_exterior (A : E → Bil E) (x : E) :
    closedAt A x ↔ ∀ u v w : E, fderiv ℝ A x u v w -
      fderiv ℝ A x v u w + fderiv ℝ A x w u v = 0 := by
  unfold closedAt
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun w => ?_
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      _ = fderiv ℝ A x u v w - fderiv ℝ A x v u w + fderiv ℝ A x w u v +
            (fderiv ℝ A x v u w - fderiv ℝ A x w u v) := by abel
      _ = _ := by rw [h, zero_add]

end ComplexFiberBundle.Geometry.Mabuchi
end

noncomputable section
open Filter Set TopologicalSpace Topology
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.ActualAut
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance topDiff (Y : ComplexManifold) : TopologicalSpace (Diffeos Y) := smoothTopology Y

variable {Y : ComplexManifold} [CompactSpace Y.carrier] {G : Subgroup (Diffeos Y)}

/-- Evaluation is continuous for the compact-open smooth tests. -/
theorem evalContinuous (h : (G : Set (Diffeos Y)) ⊆ automorphisms Y) :
    Continuous (fun z : ↥G × Y.carrier => z.1.val.val z.2) := by
  let M := Y
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨g, x⟩
  intro U hU
  let y := g.val.val x
  let c := chartAt M.model y
  have hy : y ∈ c.source := mem_chart_source M.model y
  have htarget : c.symm ⁻¹' U ∈ 𝓝 (c y) := by
    have hu : U ∈ 𝓝 (c.symm (c y)) := by
      rw [c.left_inv hy]
      exact hU
    exact c.symm.continuousAt (c.map_source hy) hu
  obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.mp htarget
  have hv : c ⁻¹' V ∈ 𝓝 y :=
    c.continuousAt hy (hV.mem_nhds hyV)
  have hg : ContinuousAt (fun z : M.carrier => g.val.val z) x :=
    ((h g.property).1 x).continuousAt
  have hpre : (fun z : M.carrier => g.val.val z) ⁻¹'
      (c.source ∩ c ⁻¹' V) ∈ 𝓝 x :=
    hg (inter_mem (c.open_source.mem_nhds hy) hv)
  have hn := inter_mem ((chartAt M.model x).open_source.mem_nhds
    (mem_chart_source M.model x)) hpre
  obtain ⟨K, hK, hKc, hsub⟩ := exists_mem_nhds_isClosed_subset hn
  let W := {k : Diffeos M | ∀ z ∈ K,
    k.val z ∈ c.source ∧ c (k.val z) ∈ V}
  have hgen : W ∈ smoothGenerators M := by
    refine ⟨x, y, K, hKc.isCompact, ?_, Or.inr (Or.inl ?_)⟩
    · intro z hz
      exact (hsub hz).1
    · exact ⟨V, hV, rfl⟩
  have hW : IsOpen W := by
    change TopologicalSpace.GenerateOpen (smoothGenerators M) W
    apply TopologicalSpace.GenerateOpen.basic
    exact hgen
  have hgw : g.val ∈ W := fun z hz => (hsub hz).2
  have hp : ContinuousAt
      (fun p : ↥G × M.carrier => p.1.val) (g, x) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have hq : ContinuousAt
      (fun p : ↥G × M.carrier => p.2) (g, x) :=
    continuous_snd.continuousAt
  have hw : ∀ᶠ p in 𝓝 (g, x), p.1.val ∈ W := hp (hW.mem_nhds hgw)
  have hk : ∀ᶠ p in 𝓝 (g, x), p.2 ∈ K := hq hK
  change ∀ᶠ p in 𝓝 (g, x), p.1.val.val p.2 ∈ U
  filter_upwards [hw, hk] with p hpW hpK
  obtain ⟨hs, ht⟩ := hpW p.2 hpK
  have hu : c.symm (c (p.1.val.val p.2)) ∈ U := hVU ht
  rw [c.left_inv hs] at hu
  exact hu

private def toMap (h : (G : Set (Diffeos Y)) ⊆ automorphisms Y) (g : ↥G) :
    C(Y.carrier,Y.carrier) := ⟨g.val.val,(h g.property).1.continuous⟩

/-- On a subgroup of biholomorphisms the topology of all smooth chart
tests is induced by the compact-open topology of the maps themselves. -/
private lemma inducingToMap (h : (G : Set (Diffeos Y)) ⊆ automorphisms Y) :
    IsInducing (toMap h) := by
  let ev : C(↥G × Y.carrier,Y.carrier) :=
    ⟨fun p => p.1.val.val p.2, evalContinuous h⟩
  have hc : Continuous (toMap h) := ev.curry.continuous
  apply isInducing_iff_nhds.mpr
  intro g
  have hle : 𝓝 g ≤ comap (toMap h) (𝓝 (toMap h g)) :=
    tendsto_iff_comap.mp (hc.tendsto g)
  refine le_antisymm hle ?_
  let l := comap (toMap h) (𝓝 (toMap h g))
  have _ : l.NeBot := (inferInstance : (𝓝 g).NeBot).mono hle
  have hm : Tendsto (toMap h) l (𝓝 (toMap h g)) := tendsto_comap
  change Tendsto (id : ↥G → ↥G) l (𝓝 g)
  apply tendsto_subtype_rng.mpr
  exact HolomorphicChartLimits.smoothTendsto Y Subtype.val g.val
    (fun k : ↥G => (h k.property).1) (h g.property).1.continuous hm

theorem firstCount (h : (G : Set (Diffeos Y)) ⊆ automorphisms Y) :
    FirstCountableTopology ↥G := (inducingToMap h).firstCountableTopology

theorem byEval {D : Type*} [TopologicalSpace D] {s : D → ↥G}
    (h : (G : Set (Diffeos Y)) ⊆ automorphisms Y)
    (hs : Continuous (fun z : D × Y.carrier => (s z.1).val.val z.2)) : Continuous s := by
  let ev : C(D × Y.carrier,Y.carrier) := ⟨fun z => (s z.1).val.val z.2,hs⟩
  exact (inducingToMap h).continuous_iff.mpr ev.curry.continuous

/-- Joint continuity of inversion follows by projecting its closed graph
over the compact fiber. -/
private lemma evalInverse (h : (G : Set (Diffeos Y)) ⊆ automorphisms Y) :
    Continuous (fun p : ↥G × Y.carrier => p.1.val.val.symm p.2) := by
  apply continuous_iff_isClosed.mpr
  intro K hK
  let P := {p : (↥G × Y.carrier) × Y.carrier |
    p.1.1.val.val p.2 = p.1.2 ∧ p.2 ∈ K}
  have hc : IsClosed P :=
    (isClosed_eq ((evalContinuous h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst)).inter (hK.preimage continuous_snd)
  have he : (fun p : ↥G × Y.carrier => p.1.val.val.symm p.2) ⁻¹' K = Prod.fst '' P := by
    ext p
    constructor
    · intro hp
      exact ⟨(p,p.1.val.val.symm p.2),⟨p.1.val.val.apply_symm_apply _,hp⟩,rfl⟩
    · rintro ⟨⟨⟨g,y⟩,x⟩,⟨(he : g.val.val x = y),hx⟩,rfl⟩
      change g.val.val.symm y ∈ K
      rwa [← he,Equiv.symm_apply_apply]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem groupTop (h : (G : Set (Diffeos Y)) ⊆ automorphisms Y) :
    IsTopologicalGroup ↥G where
  continuous_mul := by
    apply byEval h
    have h₁ : Continuous (fun p : (↥G × ↥G) × Y.carrier => p.1.2.val.val p.2) :=
      (evalContinuous h).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (evalContinuous h).comp ((continuous_fst.comp continuous_fst).prodMk h₁)
  continuous_inv := by
    apply byEval h
    exact evalInverse h

def autGroup (Y : ComplexManifold) : Subgroup (Diffeos Y) where
  carrier := automorphisms Y
  one_mem' := ⟨mdifferentiable_id,mdifferentiable_id⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨ha.1.comp hb.1,hb.2.comp ha.2⟩
  inv_mem' := by
    intro a ha
    exact ⟨ha.2,ha.1⟩

def zeroGroup (Y : ComplexManifold) [CompactSpace Y.carrier] : Subgroup (Diffeos Y) :=
  letI : IsTopologicalGroup ↥(autGroup Y) := groupTop (Y := Y) (G := autGroup Y)
    (fun _ h => h)
  (Subgroup.connectedComponentOfOne ↥(autGroup Y)).map (autGroup Y).subtype

theorem zeroGroupSet : (zeroGroup Y : Set (Diffeos Y)) = autZero Y := rfl

theorem zeroConnected : ConnectedSpace ↥(zeroGroup Y) := by
  apply isConnected_iff_connectedSpace.mp
  rw [zeroGroupSet]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

end ComplexFiberBundle.Geometry.Mabuchi.ActualAut
end

/-! A family of automorphisms parametrized near the identity yields
global smooth isotopies by multiplying such families. -/
noncomputable section
open Filter Set TopologicalSpace Topology
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.ActualAut
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
local instance topDiffIso (Y : ComplexManifold) : TopologicalSpace (Diffeos Y) := smoothTopology Y

/-- Every element of the connected automorphism group is reached by a
jointly smooth family of automorphisms with jointly smooth inverses. -/
theorem isotopyPath (Y : ComplexManifold) [CompactSpace Y.carrier] :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
    ∀ (d : ℕ) (s : (Fin d → ℝ) → ↥(zeroGroup Y)), s 0 = 1 →
      Set.range s ∈ 𝓝 (1 : ↥(zeroGroup Y)) →
      ContMDiff (𝓘(ℝ,Fin d → ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
        (fun z : (Fin d → ℝ) × Y.carrier => (s z.1).val.val z.2) →
      ContMDiff (𝓘(ℝ,Fin d → ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
        (fun z : (Fin d → ℝ) × Y.carrier => ((s z.1)⁻¹).val.val z.2) →
      ∀ g : ↥(zeroGroup Y), ∃ p : ℝ → ↥(zeroGroup Y), p 0 = 1 ∧ p 1 = g ∧
        ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
          (fun z : ℝ × Y.carrier => (p z.1).val.val z.2) ∧
        ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
          (fun z : ℝ × Y.carrier => ((p z.1)⁻¹).val.val z.2) := by
  let _ : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  intro d s hs hsOpen hdir hinv
  have hsub : (zeroGroup Y : Set (Diffeos Y)) ⊆ automorphisms Y := by
    rw [zeroGroupSet]
    rintro _ ⟨g,_,rfl⟩
    exact g.property
  have _ : IsTopologicalGroup ↥(zeroGroup Y) := groupTop hsub
  have _ : ConnectedSpace ↥(zeroGroup Y) := zeroConnected
  let Smooth (p : ℝ → ↥(zeroGroup Y)) : Prop :=
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
      (fun z : ℝ × Y.carrier => (p z.1).val.val z.2)
  have ht : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,ℝ) ∞
      (Prod.fst : ℝ × Y.carrier → ℝ) := contMDiff_fst
  have hy : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
      (Prod.snd : ℝ × Y.carrier → Y.carrier) := contMDiff_snd
  have hmul {p q : ℝ → ↥(zeroGroup Y)} (hp : Smooth p) (hq : Smooth q) :
      Smooth (fun t => p t * q t) := by
    unfold Smooth at hp hq
    exact hp.comp (ht.prodMk hq)
  let H : Subgroup ↥(zeroGroup Y) := {
    carrier := {g | ∃ p : ℝ → ↥(zeroGroup Y), p 0 = 1 ∧ p 1 = g ∧
      Smooth p ∧ Smooth (fun t => (p t)⁻¹)}
    one_mem' := ⟨fun _ => 1, rfl, rfl, hy, by simpa only [inv_one] using
      (show Smooth (fun _ => 1) from hy)⟩
    mul_mem' := by
      rintro g k ⟨p,hp0,hp1,hp,hpi⟩ ⟨q,hq0,hq1,hq,hqi⟩
      refine ⟨fun t => p t * q t, ?_, ?_, hmul hp hq, ?_⟩
      · simp only [hp0,hq0,one_mul]
      · simp only [hp1,hq1]
      · simp only [mul_inv_rev]
        exact hmul (p := fun t => (q t)⁻¹) (q := fun t => (p t)⁻¹) hqi hpi
    inv_mem' := by
      rintro g ⟨p,hp0,hp1,hp,hpi⟩
      refine ⟨fun t => (p t)⁻¹, ?_, ?_, hpi, ?_⟩
      · simp only [hp0,inv_one]
      · simp only [hp1]
      · simpa only [inv_inv] using hp }
  have hopen : IsOpen (H : Set ↥(zeroGroup Y)) := by
    apply H.isOpen_of_mem_nhds (g := 1)
    refine Filter.mem_of_superset hsOpen ?_
    rintro _ ⟨v,rfl⟩
    have hcurve : ContDiff ℝ ∞ (fun t : ℝ => t • v) := contDiff_id.smul contDiff_const
    have hpair := (hcurve.contMDiff.comp ht).prodMk hy
    exact ⟨fun t => s (t • v), by simp only [zero_smul,hs], by simp only [one_smul],
      hdir.comp hpair, hinv.comp hpair⟩
  have hclopen : IsClopen (H : Set ↥(zeroGroup Y)) := ⟨H.isClosed_of_isOpen hopen,hopen⟩
  intro g
  have hg : g ∈ (H : Set ↥(zeroGroup Y)) := by
    rw [hclopen.eq_univ ⟨1,H.one_mem⟩]
    exact mem_univ _
  exact hg

/-- Homotopy on the whole real cylinder, with the endpoints used by
the de Rham homotopy formula. -/
theorem isotopy (Y : ComplexManifold) [CompactSpace Y.carrier] :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
    ∀ (d : ℕ) (s : (Fin d → ℝ) → ↥(zeroGroup Y)), s 0 = 1 →
      Set.range s ∈ 𝓝 (1 : ↥(zeroGroup Y)) →
      ContMDiff (𝓘(ℝ,Fin d → ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
        (fun z : (Fin d → ℝ) × Y.carrier => (s z.1).val.val z.2) →
      ContMDiff (𝓘(ℝ,Fin d → ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
        (fun z : (Fin d → ℝ) × Y.carrier => ((s z.1)⁻¹).val.val z.2) →
      ∀ g ∈ autZero Y, ∃ F : ℝ × Y.carrier → Y.carrier,
        ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞ F ∧
        (∀ y, F (0,y) = y) ∧ (∀ y, F (1,y) = g.val y) := by
  intro d s hs hsOpen hdir hinv g hg
  rw [← zeroGroupSet] at hg
  obtain ⟨p,h0,h1,hp,_⟩ := isotopyPath Y d s hs hsOpen hdir hinv ⟨g,hg⟩
  refine ⟨fun z => (p z.1).val.val z.2,hp,?_,?_⟩
  · intro y
    change (p 0).val.val y = y
    rw [h0]
    rfl
  · intro y
    change (p 1).val.val y = g.val y
    rw [h1]

end ComplexFiberBundle.Geometry.Mabuchi.ActualAut
end

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi.ActualAut

variable {G V L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

private lemma chart_open {f : V → G} {q : G → V}
    (hf : Continuous f) (he : f 0 = 1)
    (hq : Tendsto q (𝓝 1) (𝓝 0))
    (hr : ∀ᶠ y in 𝓝 (1 : G), f (q y) = y)
    (hl : ∀ᶠ x in 𝓝 (0 : V), q (f x) = x) :
    ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := by
  have ht : T2Space G := by
    apply IsTopologicalGroup.t2Space_of_one_sep
    intro y hy
    by_cases h : q y = 0
    · refine ⟨{g | f (q g) = g},hr,?_⟩
      intro hg
      exact hy ((show f (q y) = y from hg).symm.trans (by rw [h,he]))
    · exact ⟨q ⁻¹' ({q y}ᶜ),hq (isClosed_singleton.isOpen_compl.mem_nhds
        (show (0:V) ≠ q y from Ne.symm h)),by simp⟩
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨r,hr₀,hball⟩ := Metric.mem_nhds_iff.mp hl
  let K := closedBall (0:V) (r/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hk : K ∈ 𝓝 (0:V) := closedBall_mem_nhds _ (half_pos hr₀)
  have hik (x : V) (hx : x ∈ K) : q (f x) = x :=
    hball (closedBall_subset_ball (half_lt_self hr₀) hx)
  have hu : f '' K ∈ 𝓝 (1 : G) := by
    filter_upwards [hr,hq hk] with y hy hqy
    exact ⟨q y,hqy,hy⟩
  let U := interior K ∩ f ⁻¹' interior (f '' K)
  refine ⟨U,isOpen_interior.inter (isOpen_interior.preimage hf),
    ⟨mem_interior_iff_mem_nhds.mpr hk,?_⟩,?_⟩
  · change f 0 ∈ interior (f '' K)
    rw [he]
    exact mem_interior_iff_mem_nhds.mpr hu
  intro W hW ho
  have hc : IsClosed (f '' (K ∩ Wᶜ)) :=
    ((hK.inter_right ho.isClosed_compl).image hf).isClosed
  have heq : f '' W = interior (f '' K) ∩ (f '' (K ∩ Wᶜ))ᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(hW hx).2,?_⟩
      rintro ⟨z,⟨hz,hz'⟩,he'⟩
      have heq : z = x := (hik z hz).symm.trans
        ((congrArg q he').trans (hik x (interior_subset (hW hx).1)))
      exact hz' (heq.symm ▸ hx)
    · rintro ⟨hy,hy'⟩
      obtain ⟨x,hx,rfl⟩ := interior_subset hy
      refine ⟨x,?_,rfl⟩
      by_contra hn
      exact hy' ⟨x,⟨hx,hn⟩,rfl⟩
  rw [heq]
  exact isOpen_interior.inter hc.isOpen_compl

private lemma implicit_zero (A : V × L → V) (hA : ContDiffAt ℝ 1 A (0,0))
    (hd : ∀ v, fderiv ℝ A (0,0) (v,0) = v) (h0 : A (0,0) = 0) :
    ∃ ψ : L → V, Tendsto ψ (𝓝 0) (𝓝 0) ∧
      ∀ᶠ z : L × V in 𝓝 (0,0), A (z.2,z.1) = 0 ↔ ψ z.1 = z.2 := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  let S := (ContinuousLinearEquiv.prodComm ℝ L V).toContinuousLinearMap
  let D := (fderiv ℝ A (0,0)).comp S
  have h' : HasStrictFDerivAt A (fderiv ℝ A (0,0)) (S (0,0)) :=
    hA.hasStrictFDerivAt hA.differentiableAt_one.hasFDerivAt one_ne_zero
  have hf : HasStrictFDerivAt (A ∘ S) D ((0:L),(0:V)) :=
    h'.comp _ S.hasStrictFDerivAt
  have he : D.comp (ContinuousLinearMap.inr ℝ L V) = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext hd
  have hi : (D.comp (ContinuousLinearMap.inr ℝ L V)).IsInvertible := by
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℝ V,rfl⟩
  refine ⟨_,hf.tendsto_implicitFunctionOfProdDomain hi,?_⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi] with z hz
  exact ⟨fun he => hz.mp (he.trans h0.symm),fun he => (hz.mpr he).trans h0⟩

theorem implicitOpen (P : G → L) (A : V × L → V) (s : V → G)
    (hP : ContinuousAt P 1) (hP0 : P 1 = 0)
    (hs : Continuous s) (hs0 : s 0 = 1)
    (hA : ContDiffAt ℝ 1 A (0,0))
    (hd : ∀ v, fderiv ℝ A (0,0) (v,0) = v)
    (h : ∀ᶠ z : V × G in 𝓝 (0,1), A (z.1, P z.2) = 0 ↔ s z.1 * z.2 = 1) :
    ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ ∀ W ⊆ U, IsOpen W → IsOpen ((fun x => (s x)⁻¹) '' W) := by
  have h0 : A (0,0) = 0 := by
    rw [← hP0]
    exact h.self_of_nhds.mpr (by simp [hs0])
  obtain ⟨ψ,hψ,hz⟩ := implicit_zero A hA hd h0
  let f := fun x => (s x)⁻¹
  let q := ψ ∘ P
  have hf : Continuous f := hs.inv
  have he : f 0 = 1 := by simp [f,hs0]
  have ht : Tendsto P (𝓝 1) (𝓝 0) := hP0 ▸ hP.tendsto
  have hq : Tendsto q (𝓝 1) (𝓝 0) := hψ.comp ht
  apply chart_open hf he hq
  · have ht' := ht.prodMk_nhds hq
    filter_upwards [(hq.prodMk_nhds tendsto_id).eventually h,ht'.eventually hz] with g hg hψ'
    have he' : s (q g) * g = 1 := hg.mp (hψ'.mpr rfl)
    exact inv_eq_of_mul_eq_one_right he'
  · have ht' : Tendsto f (𝓝 0) (𝓝 1) := he ▸ hf.continuousAt.tendsto
    filter_upwards [(tendsto_id.prodMk_nhds ht').eventually h,
      ((ht.comp ht').prodMk_nhds tendsto_id).eventually hz] with x hx hψ'
    exact hψ'.mp (hx.mpr (mul_inv_cancel _))

end ComplexFiberBundle.Geometry.Mabuchi.ActualAut
end

noncomputable section
open Filter Metric Set TopologicalSpace Topology
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
namespace ActualAut
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance topDiffS (Y : ComplexManifold) : TopologicalSpace (Diffeos Y) := smoothTopology Y
local instance realModelS (Y : ComplexManifold) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance realAtlasS (Y : ComplexManifold) : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier :=
  realAtlas Y

variable {Y : ComplexManifold} [CompactSpace Y.carrier] {G : Subgroup (Diffeos Y)}

theorem ownComponent (X : Y.carrier → Y.model) (x : Y.carrier) :
    component Y X (chartAt Y.model x) (chartAt Y.model x x) = X x := by
  let e := chartAt Y.model x
  have hx : x ∈ e.source := mem_chart_source Y.model x
  simp only [component,e.left_inv hx,e]
  have h : (fun z => chartAt Y.model x ((chartAt Y.model x).symm z)) =ᶠ[𝓝 (e x)] id :=
    (e.open_target.eventually_mem (e.map_source hx)).mono fun _ hz => e.right_inv hz
  rw [h.fderiv_eq, fderiv_id]
  rfl

theorem ownLimit {g : ℕ → Diffeos Y} {r : ℕ → ℝ} {X : Y.carrier → Y.model}
    (hv : Velocity g r X) (x : Y.carrier) :
    Tendsto (fun k => (r k)⁻¹ • (chartAt Y.model x ((g k).val x) -
      chartAt Y.model x x)) atTop (𝓝 (X x)) := by
  have hx := mem_chart_source Y.model x
  have hh := ((hv _ (standardChart Y x)).2 {x} isCompact_singleton
      (Set.singleton_subset_iff.mpr hx)).2.1.tendsto_at
        (show chartAt Y.model x x ∈ (chartAt Y.model x) '' {x} from ⟨x,rfl,rfl⟩)
  rw [ownComponent] at hh
  apply hh.congr'
  filter_upwards with k
  simp only [difference,(chartAt Y.model x).left_inv hx,← Complex.ofReal_inv]
  rfl

theorem finiteSeparation [FirstCountableTopology ↥G]
    (hG : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed : IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹' (G : Set (Diffeos Y)))) :
    ∃ n : ℕ, ∃ p : Fin n → Y.carrier, ∀ᶠ g in 𝓝 (1 : ↥G),
       (∀ i, g.val.val (p i) = p i) → g = 1 := by
  classical
  cases isEmpty_or_nonempty Y.carrier with
  | inl h =>
    exact ⟨0,Fin.elim0,Eventually.of_forall fun g _ =>
      Subtype.ext (Subtype.ext (Equiv.ext fun y => isEmptyElim y))⟩
  | inr h =>
    obtain ⟨p,hp⟩ := TopologicalSpace.exists_dense_seq Y.carrier
    obtain ⟨U,hU⟩ := (𝓝 (1 : ↥G)).exists_antitone_basis
    by_contra hn
    have hx (n : ℕ) : ∃ g ∈ U n, (∀ i < n, g.val.val (p i) = p i) ∧ g ≠ 1 := by
      by_contra! hbad
      apply hn
      refine ⟨n,fun i => p i,?_⟩
      filter_upwards [hU.mem n] with g hg hf
      exact hbad g hg fun i hi => hf ⟨i,hi⟩
    choose a ha hfix hne using hx
    have ha' : Tendsto a atTop (𝓝 1) := by
      apply tendsto_def.mpr
      intro W hw
      obtain ⟨m,_,hsub⟩ := hU.toHasBasis.mem_iff.mp hw
      filter_upwards [eventually_ge_atTop m] with n hn using hsub (hU.antitone hn (ha n))
    obtain ⟨φ,hφ,r,_,_,X,⟨x,hx⟩,hs,hv,_⟩ :=
      smallAutomorphismsYieldGroupFlow Y G hG hclosed (fun k => (a k).val)
        (fun k => (a k).property) (fun k he => hne k (Subtype.ext he))
        (tendsto_subtype_rng.mp ha')
    let W : Y.carrier → Y.model := fun y => X y
    have hz (i : ℕ) : W (p i) = 0 := by
      have h := ownLimit hv (p i)
      refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with k hk
      simp only [Function.comp_apply,hfix _ i hk,sub_self,smul_zero]
    let e := chartAt Y.model x
    have hxx := mem_chart_source Y.model x
    have hc : ContinuousAt (fun y => component Y W e (e y)) x :=
      ((hv e (standardChart Y x)).1.differentiableAt
        (e.open_target.mem_nhds (e.map_source hxx))).continuousAt.comp (e.continuousAt hxx)
    have hnon : component Y W e (e x) ≠ 0 := by rw [ownComponent]; exact hx
    have hu : {y | component Y W e (e y) ≠ 0} ∈ 𝓝 x := hc (isOpen_ne.mem_nhds hnon)
    obtain ⟨y,hy,i,rfl⟩ := mem_closure_iff_nhds.mp (hp x) _
      (inter_mem hu (e.open_source.mem_nhds hxx))
    apply hy.1
    simp only [component,e.left_inv hy.2,hz,map_zero]

end ActualAut
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric Set TopologicalSpace Topology
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
namespace ActualAut
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
local instance topDiffM (Y : ComplexManifold) : TopologicalSpace (Diffeos Y) := smoothTopology Y
local instance realModelM (Y : ComplexManifold) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance realAtlasM (Y : ComplexManifold) : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier :=
  realAtlas Y

variable {Y : ComplexManifold} [CompactSpace Y.carrier] {G : Subgroup (Diffeos Y)}


variable {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
local notation "J" => 𝓘(ℝ,Y.model)
local notation "L" => (Fin n → Y.model)

def Joint (s : D → ↥G) : Prop :=
  ContMDiff (𝓘(ℝ,D).prod J) J ∞ (fun z : D × Y.carrier => (s z.1).val.val z.2)

structure Family (s : D → ↥G) : Prop where
  center : s 0 = 1
  fwd : Joint s
  bwd : Joint (fun t => (s t)⁻¹)

theorem Joint.mul {s t : D → ↥G} (hs : Joint s) (ht : Joint t) :
    Joint (fun z => s z * t z) :=
  ContMDiff.comp hs (contMDiff_fst.prodMk ht)

theorem Family.mul {s t : D → ↥G} (hs : Family s) (ht : Family t) :
    Family (fun z => s z * t z) := by
  refine ⟨by rw [hs.center,ht.center,mul_one],hs.fwd.mul ht.fwd,?_⟩
  simp only [mul_inv_rev]
  exact ht.bwd.mul hs.bwd

theorem Joint.pre {s : D → ↥G} (hs : Joint s) (q : B →L[ℝ] D) : Joint (s ∘ q) :=
  ContMDiff.comp hs ((q.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

theorem Family.pre {s : D → ↥G} (hs : Family s) (q : B →L[ℝ] D) : Family (s ∘ q) :=
  ⟨by simp only [Function.comp_apply,map_zero,hs.center],hs.fwd.pre q,hs.bwd.pre q⟩

theorem Family.one : Family (fun _ : D => (1 : ↥G)) :=
  ⟨rfl,contMDiff_snd,by simp only [inv_one]; exact contMDiff_snd⟩

def obs (p : Fin n → Y.carrier) (g : ↥G) : L :=
  fun i => chartAt Y.model (p i) (g.val.val (p i)) - chartAt Y.model (p i) (p i)

theorem obs_zero (p : Fin n → Y.carrier) : obs p (1 : ↥G) = 0 := by
  ext i
  exact sub_self _

def move (p : Fin n → Y.carrier) (s : D → ↥G) (z : D × L) : L :=
  fun i =>
    let e := chartAt Y.model (p i)
    e ((s z.1).val.val (e.symm (z.2 i + e (p i)))) - e (p i)

theorem Family.dmove {s : D → ↥G} (hs : Family s) (p : Fin n → Y.carrier) :
    ContDiffAt ℝ ∞ (move p s) (0,0) := by
  apply contDiffAt_pi.mpr
  intro i
  let e := chartAt Y.model (p i)
  have hx : p i ∈ e.source := mem_chart_source Y.model (p i)
  let T := fun z : D × L => z.2 i + e (p i)
  have ht : ContDiffAt ℝ ∞ T (0,0) :=
    ((ContinuousLinearMap.proj i : L →L[ℝ] Y.model).contDiff.contDiffAt.comp
      _ contDiffAt_snd).add contDiffAt_const
  have h0 : T (0,0) = e (p i) := zero_add _
  have he : ContMDiffAt J J ∞ e.symm (T (0,0)) := by
    rw [h0]
    exact (contMDiffOn_chart_symm (I := J) (x := p i)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
  have hcomp := contDiffAt_fst.contMDiffAt.prodMk (he.comp _ ht.contMDiffAt)
  have hh := (ContMDiff.contMDiffAt hs.fwd).comp _ hcomp
  have he' : ContMDiffAt J J ∞ e ((s 0).val.val (e.symm (T (0,0)))) := by
    rw [h0,e.left_inv hx,hs.center]
    exact (contMDiffOn_chart (I := J) (x := p i)).contMDiffAt (e.open_source.mem_nhds hx)
  have ha := he'.comp (f := fun z : D × L => (s z.1).val.val (e.symm (T z))) (0,0) hh
  exact ha.contDiffAt.sub contDiffAt_const

theorem move_zero (s : D → ↥G) (p : Fin n → Y.carrier) (t : D) :
    move p s (t,0) = obs p (s t) := by
  ext i
  simp only [move,Pi.zero_apply,zero_add,OpenPartialHomeomorph.left_inv _
    (mem_chart_source Y.model (p i)),obs]

theorem Family.zero_move {s : D → ↥G} (hs : Family s) (p : Fin n → Y.carrier) :
    (fun z => move p s (0,z)) =ᶠ[𝓝 (0 : L)] id := by
  have ht (i : Fin n) : ∀ᶠ z in 𝓝 (0 : L),
      z i + chartAt Y.model (p i) (p i) ∈ (chartAt Y.model (p i)).target := by
    have hc : Continuous (fun z : L => z i + chartAt Y.model (p i) (p i)) :=
      (continuous_apply i).add continuous_const
    apply hc.continuousAt.eventually
    exact (chartAt Y.model (p i)).open_target.eventually_mem (by
      simp only [Pi.zero_apply,zero_add]
      exact (chartAt Y.model (p i)).map_source (mem_chart_source Y.model (p i)))
  filter_upwards [eventually_all.mpr ht] with z hz
  ext i
  simp only [move,hs.center]
  change chartAt Y.model (p i) ((chartAt Y.model (p i)).symm _) - _ = z i
  rw [OpenPartialHomeomorph.right_inv _ (hz i),add_sub_cancel_right]

theorem Family.derivObs {s : D → ↥G} (hs : Family s) (p : Fin n → Y.carrier) :
    HasFDerivAt (obs p ∘ s)
      ((fderiv ℝ (move p s) (0,0)).comp (ContinuousLinearMap.inl ℝ D L)) 0 := by
  have h := ((hs.dmove p).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun t => (t,0)) 0 (hasFDerivAt_prodMk_left 0 0)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => (move_zero s p x).symm)

theorem Family.split {s : D → ↥G} (hs : Family s) (p : Fin n → Y.carrier)
    (v : D) (w : L) :
    fderiv ℝ (move p s) (0,0) (v,w) = fderiv ℝ (obs p ∘ s) 0 v + w := by
  have h := ((hs.dmove p).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun z => (0,z)) 0 (hasFDerivAt_prodMk_right 0 0)
  have hh := (h.congr_of_eventuallyEq (hs.zero_move p).symm).fderiv
  have hw := congrArg (fun a : L →L[ℝ] L => a w) hh
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    fderiv_id, ContinuousLinearMap.id_apply] at hw
  rw [show (v,w) = (v,(0 : L)) + (0,w) by simp,map_add,← hw,(hs.derivObs p).fderiv]
  rfl

theorem move_of_mem (p : Fin n → Y.carrier) (s : D → ↥G) (t : D) (g : ↥G)
    (h : ∀ i, g.val.val (p i) ∈ (chartAt Y.model (p i)).source) :
    move p s (t,obs p g) = obs p (s t * g) := by
  ext i
  simp only [move,obs,sub_add_cancel,OpenPartialHomeomorph.left_inv _ (h i)]
  rfl

theorem Family.add {s t : D → ↥G} (hs : Family s) (ht : Family t)
    (p : Fin n → Y.carrier) (v : D) :
    fderiv ℝ (obs p ∘ fun z => s z * t z) 0 v =
      fderiv ℝ (obs p ∘ s) 0 v + fderiv ℝ (obs p ∘ t) 0 v := by
  have hmem (i : Fin n) : ∀ᶠ z in 𝓝 (0 : D), (t z).val.val (p i) ∈
      (chartAt Y.model (p i)).source := by
    have hc : Continuous (fun z => (t z).val.val (p i)) :=
      (ContMDiff.continuous ht.fwd).comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt.eventually ((chartAt Y.model (p i)).open_source.eventually_mem
      (by dsimp only; rw [ht.center]; exact mem_chart_source Y.model (p i)))
  have hv : HasFDerivAt (fun z => (z, obs p (t z)))
      ((ContinuousLinearMap.id ℝ D).prod (fderiv ℝ (obs p ∘ t) 0)) 0 :=
    (hasFDerivAt_id _).prodMk (ht.derivObs p).differentiableAt.hasFDerivAt
  have hu : HasFDerivAt (move p s) (fderiv ℝ (move p s) (0,0)) (0,obs p (t 0)) := by
    rw [ht.center,obs_zero]
    exact ((hs.dmove p).differentiableAt (by simp)).hasFDerivAt
  have he : (obs p ∘ fun z => s z * t z) =ᶠ[𝓝 (0:D)]
      move p s ∘ (fun z => (z,obs p (t z))) :=
    (eventually_all.mpr hmem).mono fun z hz => (move_of_mem p s z (t z) hz).symm
  rw [(hu.comp 0 hv |>.congr_of_eventuallyEq he).fderiv]
  exact hs.split p v _

theorem Family.preD {s : D → ↥G} (hs : Family s) (q : B →L[ℝ] D)
    (p : Fin n → Y.carrier) (v : B) :
    fderiv ℝ (obs p ∘ (s ∘ q)) 0 v = fderiv ℝ (obs p ∘ s) 0 (q v) := by
  have hh : HasFDerivAt (obs p ∘ s) (fderiv ℝ (obs p ∘ s) 0) (q 0) := by
    rw [map_zero]
    exact (hs.derivObs p).differentiableAt.hasFDerivAt
  rw [← Function.comp_assoc, (hh.comp 0 q.hasFDerivAt).fderiv]
  rfl

def directions (G : Subgroup (Diffeos Y)) (p : Fin n → Y.carrier) : Submodule ℝ L where
  carrier := {v | ∃ s : ℝ → ↥G, Family s ∧ fderiv ℝ (obs p ∘ s) 0 1 = v}
  zero_mem' := by
    refine ⟨fun _ => 1,Family.one,?_⟩
    simp only [Function.comp_def,fderiv_const_apply,zero_apply]
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨_,hs.mul ht,hs.add ht p 1⟩
  smul_mem' := by
    rintro a _ ⟨s,hs,rfl⟩
    let q : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
    refine ⟨s ∘ q,hs.pre q,?_⟩
    rw [hs.preD q]
    exact map_smul _ a (1:ℝ)

end ActualAut
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric Set TopologicalSpace Topology
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
namespace ActualAut
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
local instance topDiffD (Y : ComplexManifold) : TopologicalSpace (Diffeos Y) := smoothTopology Y
local instance realModelD (Y : ComplexManifold) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance realAtlasD (Y : ComplexManifold) : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier :=
  realAtlas Y

variable {Y : ComplexManifold} [CompactSpace Y.carrier] {G : Subgroup (Diffeos Y)}


variable {n : ℕ}
local notation "J" => 𝓘(ℝ,Y.model)
local notation "L" => (Fin n → Y.model)
local instance modelT (Y : ComplexManifold) : IsScalarTower ℝ ℂ Y.model :=
  ⟨fun r c v => by rw [Algebra.smul_def r c]; exact mul_smul (algebraMap ℝ ℂ r) c v⟩
local instance modelF (Y : ComplexManifold) : FiniteDimensional ℝ Y.model :=
  FiniteDimensional.trans ℝ ℂ Y.model


/-- Simultaneously realize a basis of the observed velocities using
products of the corresponding smooth curves, in any fixed order. -/
theorem realize (G : Subgroup (Diffeos Y)) (p : Fin n → Y.carrier) :
    ∃ s : ↥(directions G p) → ↥G, Family s ∧
      ∀ v, fderiv ℝ (obs p ∘ s) 0 v = v.val := by
  classical
  let V := directions G p
  let ι := Fin (Module.finrank ℝ V)
  let b : Module.Basis ι ℝ V := Module.finBasis ℝ V
  have ht (i : ι) : ∃ s : ℝ → ↥G, Family s ∧
      fderiv ℝ (obs p ∘ s) 0 1 = (b i).val := (b i).property
  choose t htf htd using ht
  let q (i : ι) : V →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have hsum (S : Finset ι) : ∃ s : V → ↥G, Family s ∧
      ∀ v, fderiv ℝ (obs p ∘ s) 0 v = (∑ i ∈ S, (b.repr v i) • b i : V).val := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1,Family.one,?_⟩
      intro v
      simp only [Function.comp_def,fderiv_const_apply,zero_apply,Finset.sum_empty]
      rfl
    | @insert i S hi ih =>
      obtain ⟨s,hs,hds⟩ := ih
      have h := (htf i).pre (q i)
      refine ⟨_,h.mul hs,?_⟩
      intro v
      rw [h.add hs,(htf i).preD (q i),hds,Finset.sum_insert hi]
      have he : fderiv ℝ (obs p ∘ t i) 0 (q i v) = (b.repr v i) • (b i).val := by
        calc
          _ = fderiv ℝ (obs p ∘ t i) 0 ((b.repr v i) • (1 : ℝ)) := by
            rw [smul_eq_mul,mul_one]
            rfl
          _ = _ := by rw [map_smul,htd i]
      rw [he]
      rfl
  obtain ⟨s,hs,hd⟩ := hsum Finset.univ
  exact ⟨s,hs,fun v => by rw [hd,b.sum_repr]⟩

theorem projectedSeparation [FirstCountableTopology ↥G]
    (hG : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed : IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹' (G : Set (Diffeos Y))))
    (p : Fin n → Y.carrier)
    (hp : ∀ᶠ g in 𝓝 (1 : ↥G), (∀ i, g.val.val (p i) = p i) → g = 1)
    (Q : L →L[ℝ] ↥(directions G p)) (hQ : ∀ v : ↥(directions G p), Q v.val = v)
    (he : ∀ (s : ℝ → ↥G),
      Continuous (fun z : ℝ × Y.carrier => (s z.1).val.val z.2) → Continuous s) :
    ∀ᶠ g in 𝓝 (1 : ↥G), Q (obs p g) = 0 ↔ g = 1 := by
  by_contra hf
  obtain ⟨g,hg,hb⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ g in 𝓝 (1 : ↥G), ¬ (Q (obs p g) = 0 ↔ g = 1) from not_eventually.mp hf)
  have hne (j : ℕ) : (g j).val ≠ 1 := by
    intro h
    have hx : g j = 1 := Subtype.ext h
    exact hb j (by simp [hx,obs_zero])
  have hq (j : ℕ) : Q (obs p (g j)) = 0 := by
    by_contra h
    exact hb j ⟨fun e => False.elim (h e),fun e => by simp [e,obs_zero]⟩
  obtain ⟨φ,hφ,r,hr,hz,X,⟨x,hx⟩,hsm,hvel,F,h0,ha,hi,hs,hmem⟩ :=
    smallAutomorphismsYieldGroupFlow Y G hG hclosed (fun j => (g j).val)
      (fun j => (g j).property) hne (tendsto_subtype_rng.mp hg)
  let c := fun t => (⟨F t,hmem t⟩ : ↥G)
  have hc0 : c 0 = 1 := Subtype.ext h0
  have hfam : Family c := by
    refine ⟨hc0,hs,?_⟩
    have ht : (fun t => (c t)⁻¹) = c ∘ (-(ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] ℝ) := by
      funext t
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      change F t * F (-t) = 1
      rw [← ha,add_neg_cancel,h0]
    rw [ht]
    exact Joint.pre (s := c) hs _
  let v : L := fun i => X (p i)
  have hd (y : Y.carrier) :
      HasDerivAt (fun t => chartAt Y.model y ((F t).val y)) (X y : Y.model) 0 := by
    have h := (hi y 0).2
    simp only [mfld_simps,h0,hasFDerivWithinAt_univ] at h
    let W : Y.carrier → Y.model := fun x => X x
    have h' : HasDerivAt (fun t => chartAt Y.model y ((F t).val y)) (W ((F 0).val y)) 0 := h
    rw [h0] at h'
    exact h'
  have hv : v ∈ directions G p := by
    refine ⟨c,hfam,?_⟩
    have hd' : HasDerivAt (obs p ∘ c) v 0 :=
      hasDerivAt_pi.mpr fun i => (hd (p i)).sub_const _
    rw [hd'.hasFDerivAt.fderiv]
    exact one_smul ℝ v
  have hl : Tendsto (fun j => (r j)⁻¹ • obs p (g (φ j))) atTop (𝓝 v) :=
    tendsto_pi_nhds.mpr fun i => ownLimit hvel (p i)
  have hqv : Q v = 0 := by
    apply tendsto_nhds_unique (Q.continuous.continuousAt.tendsto.comp hl)
    simp only [Function.comp_def,map_smul,hq,smul_zero]
    exact tendsto_const_nhds
  have hv0 : v = 0 := congrArg Subtype.val ((hQ ⟨v,hv⟩).symm.trans hqv)
  have hfix (t : ℝ) (i : Fin n) : (c t).val.val (p i) = p i := by
    have hh : X (p i) = 0 := congrFun hv0 i
    have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0:ℝ))
      (hsm.of_le (by simp)) (hi (p i)) (isMIntegralCurve_const hh)
      (show (F 0).val (p i) = p i by rw [h0];rfl)
    exact congrFun heq t
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), c t = 1 := by
    have ht : Tendsto c (𝓝 0) (𝓝 1) := by
      rw [← hc0]
      exact (he c hs.continuous).continuousAt.tendsto
    filter_upwards [ht.eventually hp] with t ht using ht (hfix t)
  have ex : (fun t => chartAt Y.model x ((F t).val x)) =ᶠ[𝓝 (0:ℝ)]
      (fun _ => chartAt Y.model x x) := by
    filter_upwards [heq] with t ht
    change chartAt Y.model x ((c t).val.val x) = _
    rw [ht]
    rfl
  exact hx ((hd x).unique ((hasDerivAt_const (0:ℝ) (chartAt Y.model x x)).congr_of_eventuallyEq ex))

end ActualAut
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric Set TopologicalSpace Topology
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
namespace ActualAut
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
local instance topDiffP (Y : ComplexManifold) : TopologicalSpace (Diffeos Y) := smoothTopology Y
local instance realModelP (Y : ComplexManifold) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance realAtlasP (Y : ComplexManifold) : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier :=
  realAtlas Y

variable {Y : ComplexManifold} [CompactSpace Y.carrier] {G : Subgroup (Diffeos Y)}


variable {n : ℕ}
local notation "J" => 𝓘(ℝ,Y.model)
local notation "L" => (Fin n → Y.model)
local instance modelPT (Y : ComplexManifold) : IsScalarTower ℝ ℂ Y.model :=
  ⟨fun r c v => by rw [Algebra.smul_def r c]; exact mul_smul (algebraMap ℝ ℂ r) c v⟩
local instance modelPF (Y : ComplexManifold) : FiniteDimensional ℝ Y.model :=
  FiniteDimensional.trans ℝ ℂ Y.model


theorem parameters (G : Subgroup (Diffeos Y)) (hG : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed : IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹' (G : Set (Diffeos Y)))) :
    ∃ d : ℕ, ∃ s : (Fin d → ℝ) → ↥G, Family s ∧ Continuous s ∧
      ∃ U : Set (Fin d → ℝ), IsOpen U ∧ 0 ∈ U ∧
        ∀ W ⊆ U, IsOpen W → IsOpen (s '' W) := by
  have hau : (G : Set (Diffeos Y)) ⊆ automorphisms Y := fun _ hg => autOfG hG hg
  letI := groupTop hau
  letI := firstCount hau
  obtain ⟨n,p,hp⟩ := finiteSeparation hG hclosed
  let M := Fin n → Y.model
  let V := directions G p
  obtain ⟨s,hs,hd⟩ := realize G p
  obtain ⟨K,hK⟩ := V.exists_isCompl
  let Q : M →L[ℝ] V := (V.projectionOnto K hK).toContinuousLinearMap
  have hQ (v : V) : Q v.val = v := Submodule.projectionOnto_apply_left hK v
  have hsep := projectedSeparation hG hclosed p hp Q hQ (fun _ => byEval hau)
  let A := Q ∘ move p s
  have hA : ContDiffAt ℝ 1 A (0,0) :=
    Q.contDiff.contDiffAt.comp _ ((hs.dmove p).of_le (by simp))
  have hD (v : V) : fderiv ℝ A (0,0) (v,0) = v := by
    unfold A
    rw [(Q.hasFDerivAt.comp _ ((hs.dmove p).differentiableAt (by simp)).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,hs.split,hd,add_zero]
    exact hQ v
  have hc (i : Fin n) : Continuous (fun g : ↥G => g.val.val (p i)) :=
    (evalContinuous hau).comp (continuous_id.prodMk continuous_const)
  have hP : ContinuousAt (obs p : ↥G → M) 1 := by
    apply continuousAt_pi.mpr
    intro i
    exact (((chartAt Y.model (p i)).continuousAt (mem_chart_source Y.model (p i))).comp
      (f := fun g : ↥G => g.val.val (p i)) (hc i).continuousAt).sub continuousAt_const
  have hcs : Continuous s := byEval hau (ContMDiff.continuous hs.fwd)

  have eqn : ∀ᶠ z : V × ↥G in 𝓝 (0,1), A (z.1, obs p z.2) = 0 ↔ s z.1 * z.2 = 1 := by
    have hm : Tendsto (fun z : V × ↥G => s z.1 * z.2) (𝓝 (0,1)) (𝓝 1) := by
      have h := ((hcs.comp continuous_fst).mul continuous_snd).tendsto
        (0, (1 : ↥G))
      change Tendsto (fun z : V × ↥G => s z.1 * z.2) (𝓝 (0,1)) (𝓝 (s 0 * 1)) at h
      rw [hs.center,mul_one] at h
      exact h
    have hi (i : Fin n) : ∀ᶠ z : V × ↥G in 𝓝 (0,1),
        z.2.val.val (p i) ∈ (chartAt Y.model (p i)).source :=
      ((hc i).comp continuous_snd).continuousAt.eventually
        ((chartAt Y.model (p i)).open_source.eventually_mem (mem_chart_source Y.model (p i)))
    filter_upwards [hm.eventually hsep,eventually_all.mpr hi] with z hz hzi
    unfold A
    rw [Function.comp_apply,move_of_mem _ _ _ _ hzi]
    exact hz
  obtain ⟨U,hU,h0,hopen⟩ := implicitOpen (obs p) A s hP (obs_zero p) hcs hs.center hA hD eqn
  let d := Module.finrank ℝ V
  let f : (Fin d → ℝ) ≃L[ℝ] V := (Module.finBasis ℝ V).equivFun.symm.toContinuousLinearEquiv
  have hs' : Family (fun v => (s v)⁻¹) := ⟨by simp [hs.center],hs.bwd,by simp only [inv_inv];exact hs.fwd⟩
  refine ⟨d,_,hs'.pre f.toContinuousLinearMap,(hcs.inv.comp f.continuous),
    f ⁻¹' U,hU.preimage f.continuous,by simpa using h0,?_⟩
  intro W hW ho
  change IsOpen (((fun v => (s v)⁻¹) ∘ f) '' W)
  rw [image_comp]
  exact hopen _ (image_subset_iff.mpr hW) (f.toHomeomorph.isOpenMap _ ho)

end ActualAut
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric Set TopologicalSpace Topology
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open ActualAut

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- The orbit lives in the actual space of positive smooth (1,1)-forms
cohomologous to w₀ in the real de Rham complex. The orbit topology is the
subspace topology of compact-open smooth coefficient tests. -/
theorem closedPullbackSubgroup (Y : ComplexManifold) [CompactSpace Y.carrier]
    (G : Subgroup (Diffeos Y)) (hsub : (G : Set _) ⊆ autZero Y)
    (hclosed : letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
       IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹' (G : Set (Diffeos Y)))) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∀ w0 : Y.carrier → Bil Y.model, IsKahler w0 →
      letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
      let S := {η : ↥(H0 w0) | ∃ g ∈ G, η.val = pullTwo w0 g.val}
      w0 ∈ H0 w0 ∧ (∀ g ∈ G, pullTwo w0 g.val ∈ H0 w0) ∧
        IsClosed S ∧ HasEmbeddedCharts S := by
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  intro w0 hw
  letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  have hs0 : (zeroGroup Y : Set (Diffeos Y)) ⊆ autZero Y := zeroGroupSet.le
  have hc0 : IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹'
      (zeroGroup Y : Set (Diffeos Y))) := by
    rw [zeroGroupSet]
    simpa using (isClosed_univ : IsClosed (univ : Set ↥(autZero Y)))
  obtain ⟨d,s,hs,_,U,hU,h0,ho⟩ := parameters (zeroGroup Y) hs0 hc0
  have hsO : range s ∈ 𝓝 (1 : ↥(zeroGroup Y)) :=
    mem_of_superset ((ho U Subset.rfl hU).mem_nhds ⟨0,h0,hs.center⟩) (image_subset_range s U)
  obtain ⟨hh,hm⟩ := autZero_pull_mem Y w0 hw (isotopy Y d s hs.center hsO hs.fwd hs.bwd)
  letI := groupTop (G := G) (fun _ h => autOfG hsub h)
  let a := fun g : ↥G => (⟨pullTwo w0 g.val.val, hm _ (hsub g.property)⟩ : ↥(H0 w0))
  have ha (g : ↥G) : (a g).val = pullTwo w0 g.val.val := rfl
  obtain ⟨hac,hcl,hao⟩ := pullOrbitContinuousClosed Y G hsub hclosed w0 hw a ha
  obtain ⟨e,t,ht,htc,V,hV,h0',ho'⟩ := parameters G hsub hclosed
  have he : {η : ↥(H0 w0) | ∃ g ∈ G, η.val = pullTwo w0 g.val} = range a := by
    ext η
    constructor
    · rintro ⟨g,hg,he⟩
      exact ⟨⟨g,hg⟩,Subtype.ext he.symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g.val,g.property,rfl⟩
  dsimp only
  rw [he]
  exact ⟨hh,fun g hg => hm g (hsub hg),hcl.isClosed_range,
    pullOrbitCharts Y G hsub w0 hw a ha hac hao e t V hV ⟨0,h0'⟩ htc ht.fwd ho'⟩

/-- Li–Sheng, Lemma 5.26, with the whole identity component as specified
in the paper. No Lie chart or cohomology representative is an input. -/
theorem closedPullbackOrbit (Y : ComplexManifold) [CompactSpace Y.carrier] :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∀ w0 : Y.carrier → Bil Y.model, IsKahler w0 →
      letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
      let S := {η : ↥(H0 w0) | ∃ g ∈ autZero Y, η.val = pullTwo w0 g.val}
      w0 ∈ H0 w0 ∧ (∀ g ∈ autZero Y, pullTwo w0 g.val ∈ H0 w0) ∧
        IsClosed S ∧ HasEmbeddedCharts S := by
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  have hc : IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹'
      (zeroGroup Y : Set (Diffeos Y))) := by
    rw [zeroGroupSet]
    simpa using (isClosed_univ : IsClosed (univ : Set ↥(autZero Y)))
  exact closedPullbackSubgroup Y (zeroGroup Y) zeroGroupSet.le hc

end ComplexFiberBundle.Geometry.Mabuchi
end
