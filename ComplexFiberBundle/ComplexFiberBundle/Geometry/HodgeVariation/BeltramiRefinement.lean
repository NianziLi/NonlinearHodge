import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameRefinement
import ComplexFiberBundle.Geometry.Energy.HitchinWeightedIntegral

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Refines

set_option maxHeartbeats 2400000

variable {S κ δ : Type*} [TopologicalSpace S]
    {j : CurveAtlas S κ} {l : CurveAtlas S δ} {ρ : δ → κ}
    (R : Refines j l ρ)

include R in
theorem jac (i k : δ) (x : S) :
    l.jac i k x = j.jac (ρ i) (ρ k) x := by
  unfold CurveAtlas.jac
  rw [R.eq i,R.eq k,R.inv i]

def field (R : Refines j l ρ) (V : TangentField j) : TangentField l where
  v i := V.v (ρ i)
  smooth i z hz := V.smooth _ z (R.target i hz)
  law i k x hi hk := by
    rw [R.jac,R.eq i,R.eq k]
    exact V.law _ _ x (R.source i hi) (R.source k hk)

def rep (R : Refines j l ρ) (m : BeltramiRep j) : BeltramiRep l where
  v i := m.v (ρ i)
  smooth i z hz := m.smooth _ z (R.target i hz)
  law i k x hi hk := by
    rw [R.jac,R.eq i,R.eq k]
    exact m.law _ _ x (R.source i hi) (R.source k hk)

def tangent (R : Refines j l ρ) : RealTangent j → RealTangent l :=
  Quot.lift (fun m => classOf (R.rep m)) (by
    intro m n h
    apply Quot.sound
    obtain ⟨V,hV⟩ := h
    exact ⟨R.field V,fun i z hz => hV _ _ (R.target i hz)⟩)

include R in
theorem coarsen_smooth (p : Cut l) (k : κ) (z : ℂ) (hz : z ∈ (j.e k).target) :
    ContDiffAt ℝ ∞ (fun y => p.w ((j.e k).symm y)) z := by
  let x := (j.e k).symm z
  have hx : x ∈ (j.e k).source := (j.e k).map_target hz
  obtain ⟨i,hi⟩ := l.cover x
  have hd := smooth_chart_change j k (ρ i) x hx (R.source i hi)
  rw [(j.e k).right_inv hz,← R.eq i] at hd
  have hp := p.smooth i (l.e i x) ((l.e i).map_source hi)
  have hnear : ∀ᶠ y in 𝓝 z, (j.e k).symm y ∈ (l.e i).source :=
    ((j.e k).symm.continuousAt hz).eventually ((l.e i).open_source.mem_nhds hi)
  apply (hp.comp z hd).congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  exact congrArg p.w ((l.e i).left_inv hy).symm

def cut (R : Refines j l ρ) (p : Cut l) : Cut j :=
  ⟨ρ p.i,p.K,p.compact,p.inside.trans (R.source p.i),p.w,p.nonneg,p.vanish,R.coarsen_smooth p⟩

def atlas (R : Refines j l ρ) {T : Type*} (U : AtlasPartition l T) : AtlasPartition j T :=
  ⟨fun t => R.cut (U.p t),U.locallyFinite,U.total⟩

theorem local_integral (p : Cut l) (m : BeltramiRep j)
    {q : quadratic j} {r : quadratic l}
    (h : ∀ i z, z ∈ (l.e i).target → r.val i z = q.val (ρ i) z) :
    localIntegral p (R.rep m) r = localIntegral (R.cut p) m q := by
  unfold localIntegral
  rw [← integral_indicator (l.e p.i).open_target.measurableSet,
    ← integral_indicator (j.e (R.cut p).i).open_target.measurableSet]
  apply congrArg (fun f : ℂ → ℂ => ∫ z, f z)
  funext z
  by_cases hz : z ∈ (l.e p.i).target
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z ∈ (j.e (R.cut p).i).target from
      R.target p.i hz),h _ _ hz,R.inv]
    rfl
  rw [Set.indicator_of_notMem hz]
  by_cases hy : z ∈ (j.e (R.cut p).i).target
  · rw [Set.indicator_of_mem hy]
    have hn : (j.e (R.cut p).i).symm z ∉ (R.cut p).K := by
      intro hm
      have hi : (j.e (ρ p.i)).symm z ∈ (l.e p.i).source := p.inside hm
      have ht := (l.e p.i).map_source hi
      rw [R.eq p.i,(j.e (ρ p.i)).right_inv hy] at ht
      exact hz ht
    rw [Cut.c,(R.cut p).vanish _ hn,Complex.ofReal_zero,zero_mul]
  · rw [Set.indicator_of_notMem hy]

theorem integral [T2Space S] [CompactSpace S] (ξ : RealTangent j)
    {q : quadratic j} {r : quadratic l}
    (h : ∀ i z, z ∈ (l.e i).target → r.val i z = q.val (ρ i) z) :
    functional (R.tangent ξ) r = functional ξ q := by
  obtain ⟨W⟩ := partition_exists l
  induction ξ using Quot.inductionOn with
  | h m =>
    have h₁ := (coordinateIndependenceAndDescent.{_,_,_,0,0} (classOf (R.rep m)) _ rfl).1 _ rfl _ W.atlas r
    have h₂ := (coordinateIndependenceAndDescent.{_,_,_,0,0} (classOf m) _ rfl).1 _ rfl _ (R.atlas W.atlas) q
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    unfold chartIntegral
    congr 1
    apply tsum_congr
    intro a
    exact R.local_integral _ m h

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Refines
end
