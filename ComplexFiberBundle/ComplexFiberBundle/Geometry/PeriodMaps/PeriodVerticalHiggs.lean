import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedCotangentQuotient
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodKodairaSpencer
import ComplexFiberBundle.Geometry.PeriodMaps.ZeroHiggsCocycle
import ComplexFiberBundle.Geometry.PeriodMaps.ReesAlong

/-! Descent of the weight-one field in product and cotangent charts. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Flat
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Picard
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Torus
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.ScalarHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RelativeDifferential

namespace ComplexFiberBundle.Geometry.PeriodMaps
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section AbstractDescent
variable {Sv Ev I : Type*} {k : ℕ} [TopologicalSpace Sv] [TopologicalSpace (Point Sv k)]
  [NormedAddCommGroup Ev] [NormedSpace ℂ Ev] (V : Variation Sv Ev I k)

/-- The descended vertical Kodaira–Spencer field on `F ×_S A` in a product chart
`z = ((x, b), u)`: it moves only the abelian fiber coordinate `b` by `ks(x, u, ξ)`. -/
def productKS (i : Sheet V) (z : (Ev × PeriodCharts.D k) × PeriodCharts.D k) (ξ : Ev) :
    (Ev × PeriodCharts.D k) × PeriodCharts.D k :=
  ((0, (V.ch i.id).ks z.1.1 z.2 ξ), 0)

/-- The descended vertical Kodaira–Spencer field on `T^*_{A/S}` in a cotangent chart,
obtained by pushing `productKS` forward along the polarized biholomorphism `cotangentEquiv`. -/
def cotangentKS (i : Sheet V) (z : (Ev × PeriodCharts.D k) × PeriodCharts.D k) (ξ : Ev) :
    (Ev × PeriodCharts.D k) × Cov k :=
  fderiv ℂ (fun w => V.cotangentAtlas.chart i (V.cotangentEquiv ((V.productAtlas.chart i).symm w)))
    z (productKS V i z ξ)

theorem productKS_shift (i : Sheet V) (x : Ev) (b w u : PeriodCharts.D k) (ξ : Ev) :
    productKS V i ((x, b + w), u) ξ = productKS V i ((x, b), u) ξ := rfl

theorem productKS_extension (i : Sheet V) {x : Ev} (hx : x ∈ (V.ch i.id).base.target)
    (b : PeriodCharts.D k) {a : Ev → PeriodCharts.D k} (ha : DifferentiableAt ℂ a x) (ξ : Ev) :
    (((V.ch i.id).loc x).p (fderiv ℂ (fun y => ((V.ch i.id).loc y).j (a y)) x ξ)) =
      (productKS V i ((x, b), a x) ξ).1.2 :=
  (V.ch i.id).ks_extension hx ha ξ

theorem productKS_hol [FiniteDimensional ℂ Ev] (i : Sheet V)
    {z : (Ev × PeriodCharts.D k) × PeriodCharts.D k} (hz : z.1.1 ∈ (V.ch i.id).base.target)
    (ξ : Ev) :
    DifferentiableAt ℂ (fun w : ((Ev × PeriodCharts.D k) × PeriodCharts.D k) × Ev =>
      productKS V i w.1 w.2) (z, ξ) := by
  have hks := (V.ch i.id).ks_hol hz z.2 ξ
  have hmap : DifferentiableAt ℂ
      (fun w : ((Ev × PeriodCharts.D k) × PeriodCharts.D k) × Ev =>
        ((w.1.1.1, w.1.2), w.2)) (z, ξ) :=
    ((differentiableAt_fst.fst.fst).prodMk differentiableAt_fst.snd).prodMk differentiableAt_snd
  have hcomp := hks.comp (z, ξ) hmap
  exact ((differentiableAt_const (0 : Ev)).prodMk hcomp).prodMk
    (differentiableAt_const (0 : PeriodCharts.D k))

/-- Because `productKS` is independent of the abelian fiber coordinate `b` and points
purely in the `b`-direction, its directional derivative along any other `productKS`
vanishes identically (commutativity / integrability). -/
theorem productKS_commute (i : Sheet V) (z : (Ev × PeriodCharts.D k) × PeriodCharts.D k)
    (ξ₁ ξ₂ : Ev) :
    fderiv ℂ (fun w => productKS V i w ξ₂) z (productKS V i z ξ₁) = 0 := by
  let g : PeriodCharts.D k → (Ev × PeriodCharts.D k) × PeriodCharts.D k :=
    fun b => ((z.1.1, b), z.2)
  have hg : HasFDerivAt g
      (((0 : PeriodCharts.D k →L[ℂ] Ev).prod (ContinuousLinearMap.id ℂ (PeriodCharts.D k))).prod
        (0 : PeriodCharts.D k →L[ℂ] PeriodCharts.D k)) z.1.2 :=
    ((hasFDerivAt_const z.1.1 z.1.2).prodMk (hasFDerivAt_id z.1.2)).prodMk
      (hasFDerivAt_const z.2 z.1.2)
  by_cases hd : DifferentiableAt ℂ (fun w => productKS V i w ξ₂) z
  · have hcomp := (hd.hasFDerivAt.comp z.1.2 hg).fderiv
    have hzero : fderiv ℂ ((fun w => productKS V i w ξ₂) ∘ g) z.1.2 = 0 := by
      exact (hasFDerivAt_const (productKS V i z ξ₂) z.1.2).fderiv
    have happ := congrArg (fun L : PeriodCharts.D k →L[ℂ] _ => L ((V.ch i.id).ks z.1.1 z.2 ξ₁))
      (hcomp.symm.trans hzero)
    simpa [productKS] using happ
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- Under a change of product charts, `productKS` transforms covariantly by the
differential of the chart transition and the base chart differential. -/
theorem productKS_change (i j : Sheet V)
    {z : (Ev × PeriodCharts.D k) × PeriodCharts.D k}
    (hz : z ∈ (V.productAtlas.chart i).target)
    (hj : (V.productAtlas.chart i).symm z ∈ (V.productAtlas.chart j).source) (ξ : Ev) :
    fderiv ℂ (fun w => V.productAtlas.chart j ((V.productAtlas.chart i).symm w)) z
        (productKS V i z ξ) =
      productKS V j (V.productAtlas.chart j ((V.productAtlas.chart i).symm z))
        (fderiv ℂ (fun x => (V.ch j.id).base ((V.ch i.id).base.symm x)) z.1.1 ξ) := by
  have hz1 : z.1 ∈ i.e.target := hz
  have hj1 : i.e.symm z.1 ∈ j.e.source := hj
  have hdiff : DifferentiableAt ℂ
      (fun w => V.productAtlas.chart j ((V.productAtlas.chart i).symm w)) z :=
    V.productAtlas.hol i j z hz hj
  let g : PeriodCharts.D k → (Ev × PeriodCharts.D k) × PeriodCharts.D k :=
    fun b => ((z.1.1, b), z.2)
  have hg : HasFDerivAt g
      (((0 : PeriodCharts.D k →L[ℂ] Ev).prod (ContinuousLinearMap.id ℂ (PeriodCharts.D k))).prod
        (0 : PeriodCharts.D k →L[ℂ] PeriodCharts.D k)) z.1.2 :=
    ((hasFDerivAt_const z.1.1 z.1.2).prodMk (hasFDerivAt_id z.1.2)).prodMk
      (hasFDerivAt_const z.2 z.1.2)
  have hcomp := (hdiff.hasFDerivAt.comp z.1.2 hg).fderiv
  have hval : fderiv ℂ (fun w => V.productAtlas.chart j ((V.productAtlas.chart i).symm w)) z
        (productKS V i z ξ) =
      fderiv ℂ (fun b => V.productAtlas.chart j ((V.productAtlas.chart i).symm (g b))) z.1.2
        ((V.ch i.id).ks z.1.1 z.2 ξ) := by
    have := congrArg (fun L : PeriodCharts.D k →L[ℂ] _ => L ((V.ch i.id).ks z.1.1 z.2 ξ)) hcomp
    simpa [Function.comp_def, productKS] using this.symm
  rw [hval]
  let s := orbitBase V.fiber (i.e.symm z.1)
  have hs_eq : (V.ch i.id).base.symm z.1.1 = s :=
    ((V.ch i.id).base_of_target i.chart hz1).symm
  have hsi : s ∈ (V.ch i.id).base.source :=
    (V.ch i.id).base_of_source i.chart (i.e.map_target hz1)
  have hsj : s ∈ (V.ch j.id).base.source :=
    (V.ch j.id).base_of_source j.chart hj1
  have hlc := (V.ch i.id).lift_change (V.ch j.id) (V.bHol i.id j.id) i.chart j.chart hz1 hj1
  have hv := (V.ch i.id).vertical_change (V.ch j.id) i.chart j.chart hz1 hj1 hlc
  have hinc : Continuous (fun b : PeriodCharts.D k => (z.1.1, b)) :=
    continuous_const.prodMk continuous_id
  have hlim : Tendsto (fun b : PeriodCharts.D k => (z.1.1, b)) (𝓝 z.1.2) (𝓝 z.1) :=
    hinc.continuousAt
  have h1 : HasFDerivAt (fun b : PeriodCharts.D k => (j.e (i.e.symm (z.1.1, b))).1) (0 : PeriodCharts.D k →L[ℂ] Ev) z.1.2 := by
    apply (hasFDerivAt_const (𝕜 := ℂ) ((V.ch j.id).base s) z.1.2).congr_of_eventuallyEq
    filter_upwards [hlim.eventually (i.e.open_target.mem_nhds hz1),
      hlim.eventually ((i.e.symm.continuousAt hz1).eventually_mem (j.e.open_source.mem_nhds hj1))]
      with b hb1 hb2
    have hsb : orbitBase V.fiber (i.e.symm (z.1.1, b)) = s :=
      ((V.ch i.id).base_of_target i.chart hb1).trans ((V.ch i.id).base_of_target i.chart hz1).symm
    have hje : (j.e (i.e.symm (z.1.1, b))).1 = (V.ch j.id).base (orbitBase V.fiber (i.e.symm (z.1.1, b))) := by
      have h := (V.ch j.id).base_of_target j.chart (j.e.map_source hb2)
      have h' := congrArg (V.ch j.id).base h
      rw [(V.ch j.id).base.right_inv (((V.ch j.id).target_iff _).mp (j.chart.1 (j.e.map_source hb2))), j.e.left_inv hb2] at h'
      exact h'.symm
    rw [hje, hsb]
  have h3 : HasFDerivAt (fun b : PeriodCharts.D k =>
      (V.ch j.id).ff (orbitBase V.fiber (i.e.symm (z.1.1, b)))
        (((V.ch i.id).ff (orbitBase V.fiber (i.e.symm (z.1.1, b)))).symm z.2))
      (0 : PeriodCharts.D k →L[ℂ] PeriodCharts.D k) z.1.2 := by
    apply (hasFDerivAt_const (𝕜 := ℂ) ((V.ch j.id).ff s (((V.ch i.id).ff s).symm z.2)) z.1.2).congr_of_eventuallyEq
    filter_upwards [hlim.eventually (i.e.open_target.mem_nhds hz1)] with b hb1
    have hsb : orbitBase V.fiber (i.e.symm (z.1.1, b)) = s :=
      ((V.ch i.id).base_of_target i.chart hb1).trans ((V.ch i.id).base_of_target i.chart hz1).symm
    rw [hsb]
  have hall : HasFDerivAt
      (fun b => V.productAtlas.chart j ((V.productAtlas.chart i).symm (g b)))
      (((0 : PeriodCharts.D k →L[ℂ] Ev).prod
        (((V.ch i.id).bb s).symm.trans ((V.ch j.id).bb s)).toContinuousLinearMap).prod
        (0 : PeriodCharts.D k →L[ℂ] PeriodCharts.D k)) z.1.2 :=
    (h1.prodMk hv).prodMk h3
  rw [hall.fderiv]
  have hbase_i : (V.ch i.id).base s = z.1.1 := by
    rw [← hs_eq]
    exact (V.ch i.id).base.right_inv (((V.ch i.id).target_iff _).mp (i.chart.1 hz1))
  have hbase_j : (V.productAtlas.chart j ((V.productAtlas.chart i).symm z)).1.1 = (V.ch j.id).base s := by
    change (j.e (i.e.symm z.1)).1 = _
    have h := (V.ch j.id).base_of_target j.chart (j.e.map_source hj1)
    have h' := congrArg (V.ch j.id).base h
    rw [(V.ch j.id).base.right_inv (((V.ch j.id).target_iff _).mp (j.chart.1 (j.e.map_source hj1))), j.e.left_inv hj1] at h'
    exact h'.symm
  have hu_j : (V.productAtlas.chart j ((V.productAtlas.chart i).symm z)).2 =
      (V.ch j.id).ff s (((V.ch i.id).ff s).symm z.2) := rfl
  have hks := V.ks_change i.id j.id s hsi hsj z.2 ξ
  rw [hbase_i] at hks
  simp only [ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, productKS,
    hbase_j, hu_j, ← hks]

/-- On `T^*_{A/S}`, pushing `productKS` forward along the polarized biholomorphism
`cotangentEquiv` fixes the base and cotangent fiber coordinates and moves only the
abelian fiber coordinate `b` by `ks(x, u, ξ)`. -/
theorem cotangentKS_apply (i : Sheet V)
    {z : (Ev × PeriodCharts.D k) × PeriodCharts.D k}
    (hz : z ∈ (V.productAtlas.chart i).target) (ξ : Ev) :
    cotangentKS V i z ξ = ((0, (V.ch i.id).ks z.1.1 z.2 ξ), 0) := by
  have hsrc : V.cotangentEquiv ((V.productAtlas.chart i).symm z) ∈ (V.cotangentAtlas.chart i).source :=
    i.e.map_target hz
  have hdiff : DifferentiableAt ℂ
      (fun w => V.cotangentAtlas.chart i (V.cotangentEquiv ((V.productAtlas.chart i).symm w))) z :=
    (V.cotangent_hol i i z hz hsrc).2
  let g : PeriodCharts.D k → (Ev × PeriodCharts.D k) × PeriodCharts.D k :=
    fun b => ((z.1.1, b), z.2)
  have hg : HasFDerivAt g
      (((0 : PeriodCharts.D k →L[ℂ] Ev).prod (ContinuousLinearMap.id ℂ (PeriodCharts.D k))).prod
        (0 : PeriodCharts.D k →L[ℂ] PeriodCharts.D k)) z.1.2 :=
    ((hasFDerivAt_const z.1.1 z.1.2).prodMk (hasFDerivAt_id z.1.2)).prodMk
      (hasFDerivAt_const z.2 z.1.2)
  have hcomp := (hdiff.hasFDerivAt.comp z.1.2 hg).fderiv
  have hval : cotangentKS V i z ξ =
      fderiv ℂ (fun b => V.cotangentAtlas.chart i
        (V.cotangentEquiv ((V.productAtlas.chart i).symm (g b)))) z.1.2
        ((V.ch i.id).ks z.1.1 z.2 ξ) := by
    have := congrArg (fun L : PeriodCharts.D k →L[ℂ] _ => L ((V.ch i.id).ks z.1.1 z.2 ξ)) hcomp
    simpa [Function.comp_def, cotangentKS, productKS] using this.symm
  rw [hval]
  have hinc : Continuous (fun b : PeriodCharts.D k => (z.1.1, b)) :=
    continuous_const.prodMk continuous_id
  have hlim : Tendsto (fun b : PeriodCharts.D k => (z.1.1, b)) (𝓝 z.1.2) (𝓝 z.1) :=
    hinc.continuousAt
  let s := orbitBase V.fiber (i.e.symm z.1)
  have h1 : HasFDerivAt (fun b : PeriodCharts.D k =>
      (V.cotangentAtlas.chart i (V.cotangentEquiv ((V.productAtlas.chart i).symm (g b)))).1)
      ((0 : PeriodCharts.D k →L[ℂ] Ev).prod (ContinuousLinearMap.id ℂ (PeriodCharts.D k))) z.1.2 := by
    apply ((hasFDerivAt_const z.1.1 z.1.2).prodMk (hasFDerivAt_id z.1.2)).congr_of_eventuallyEq
    filter_upwards [hlim.eventually (i.e.open_target.mem_nhds hz)] with b hb
    exact i.e.right_inv hb
  have h2 : HasFDerivAt (fun b : PeriodCharts.D k =>
      (V.cotangentAtlas.chart i (V.cotangentEquiv ((V.productAtlas.chart i).symm (g b)))).2)
      (0 : PeriodCharts.D k →L[ℂ] Cov k) z.1.2 := by
    apply (hasFDerivAt_const (𝕜 := ℂ)
      (V.cotangentAtlas.chart i (V.cotangentEquiv ((V.productAtlas.chart i).symm z))).2 z.1.2).congr_of_eventuallyEq
    filter_upwards [hlim.eventually (i.e.open_target.mem_nhds hz)] with b hb
    have hsb : orbitBase V.fiber (i.e.symm (z.1.1, b)) = s :=
      ((V.ch i.id).base_of_target i.chart hb).trans ((V.ch i.id).base_of_target i.chart hz).symm
    change V.dualFrame i (i.e.symm (z.1.1, b))
        (toCotangent (V.fiber (orbitBase V.fiber (i.e.symm (z.1.1, b))))
          (((V.ch i.id).ff (orbitBase V.fiber (i.e.symm (z.1.1, b)))).symm z.2)) =
      V.dualFrame i (i.e.symm z.1)
        (toCotangent (V.fiber s) (((V.ch i.id).ff s).symm z.2))
    simp only [dualFrame, hsb]
    rfl
  rw [(h1.prodMk h2).fderiv]
  simp

/-- Uniqueness of the descended field: because the quotient map `q = V.sumOrbit` is
locally biholomorphic in each chart, any vertical field on `T^*_{A/S}` satisfying
`θ̄_ξ(q(u, b)) = dq_{(u, b)}(0, p_s(∇_{GM, ξ} ũ))` is uniquely equal to `cotangentKS`. -/
theorem cotangentKS_unique (i : Sheet V)
    {z : (Ev × PeriodCharts.D k) × PeriodCharts.D k}
    (hz : z ∈ (V.productAtlas.chart i).target) (ξ : Ev)
    (θ : (Ev × PeriodCharts.D k) × Cov k)
    (hθ : θ = fderiv ℂ (fun w => V.cotangentAtlas.chart i
      (V.cotangentEquiv (V.productEquiv (V.sumOrbit ((V.sumAtlas.chart i.id).symm w))))) z
      (productKS V i z ξ)) :
    θ = cotangentKS V i z ξ := by
  have heq : (fun w => V.cotangentAtlas.chart i
      (V.cotangentEquiv (V.productEquiv (V.sumOrbit ((V.sumAtlas.chart i.id).symm w))))) =ᶠ[𝓝 z]
      (fun w => V.cotangentAtlas.chart i (V.cotangentEquiv ((V.productAtlas.chart i).symm w))) := by
    filter_upwards [(V.productAtlas.target_open i).mem_nhds hz] with w hw
    have hpe : V.productEquiv (V.sumOrbit ((V.sumAtlas.chart i.id).symm w)) =
        (V.productAtlas.chart i).symm w := by
      rw [V.productEquiv_apply]
      have hq : orbitMap V.fiber ((V.ch i.id).coord.symm w.1) = i.e.symm w.1 :=
        (i.chart.2 w.1 hw).symm
      have hb : ((V.ch i.id).coord.symm w.1).base = orbitBase V.fiber (i.e.symm w.1) := by
        rw [← hq]; rfl
      change LPoint.mk (orbitMap V.fiber ((V.ch i.id).coord.symm w.1))
          (((V.ch i.id).ff ((V.ch i.id).coord.symm w.1).base).symm w.2) =
        LPoint.mk (i.e.symm w.1)
          (((V.ch i.id).ff (orbitBase V.fiber (i.e.symm w.1))).symm w.2)
      exact congrArg₂ LPoint.mk hq (by rw [hb])
    rw [hpe]
  rw [hθ, heq.fderiv_eq]
  rfl

end AbstractDescent

end ComplexFiberBundle.Geometry.PeriodMaps
end

/-! Equality of the isomonodromy residual and the descended field in product
and cotangent charts. Both the horizontal equation and the pushforward use
the coordinate maps of the period quotient. -/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}


open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
variable {S E I : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

/-- Chart order is base, abelian coordinate, Hodge coordinate. -/
def inProduct (x : E) (v : Pair k) := ((x,v.2),v.1)
def vertical (E : Type*) [Zero E] (v : Pair k) := (((0 : E),v.2),v.1)

theorem residual_comparison (i : Sheet V) {x : E} {z : E → Pair k}
    (hz : DifferentiableAt ℂ z x)
    (h : inProduct x (z x) ∈ (V.productAtlas.chart i).target) (ξ : E)
    (Y : ℂ → Pair k) (hY : ContinuousAt Y 0)
    (he : ∀ t : ℂ, t ≠ 0 → Horizontal (V.ch i.id) z x ξ t (Y t)) :
    vertical E (Y 0) = productKS V i (inProduct x (z x)) ξ ∧
    fderiv ℂ (fun w => V.cotangentAtlas.chart i
        (V.cotangentEquiv (V.productEquiv (V.sumOrbit ((V.sumAtlas.chart i.id).symm w)))))
      (inProduct x (z x)) (vertical E (Y 0)) =
        cotangentKS V i (inProduct x (z x)) ξ := by
  have hx : x ∈ (V.ch i.id).base.target :=
    ((V.ch i.id).target_iff _).mp (i.chart.1 h)
  have eq : vertical E (Y 0) = productKS V i (inProduct x (z x)) ξ := by
    rw [unique_lift _ hx hz ξ Y hY he,central_lift _ hx hz]
    rfl
  refine ⟨eq,?_⟩
  rw [eq]
  exact cotangentKS_unique V i h ξ _ rfl

/-- A jointly holomorphic matrix on the Rees chart is characterized, away
from zero, by the vanishing derivative of the de Rham coordinate. -/
theorem residual_matrix [FiniteDimensional ℂ E] (i : Sheet V)
    {x : E} {q : Pair k} (h : inProduct x q ∈ (V.productAtlas.chart i).target)
    (ξ : E) :
    let c := V.ch i.id
    let X := matrix c x q ξ
    (∀ t, DifferentiableAt ℂ
      (fun u : Args E k => matrix c u.1.1 u.1.2 u.2.1 u.2.2) ((x,q),ξ,t)) ∧
    (∀ t : ℂ, t ≠ 0 → ∀ Y, Horizontal c (fun _ => q) x ξ t Y ↔ Y = X t) ∧
    vertical E (X 0) = productKS V i (inProduct x q) ξ ∧
    fderiv ℂ (fun w => V.cotangentAtlas.chart i
        (V.cotangentEquiv (V.productEquiv (V.sumOrbit ((V.sumAtlas.chart i.id).symm w)))))
      (inProduct x q) (vertical E (X 0)) =
        cotangentKS V i (inProduct x q) ξ := by
  let c := V.ch i.id
  have hx : x ∈ c.base.target :=
    ((V.ch i.id).target_iff _).mp (i.chart.1 h)
  have hz : DifferentiableAt ℂ (fun _ : E => q) x := differentiableAt_const _
  have hl : horizontalLift c (fun _ => q) x ξ = matrix c x q ξ :=
    funext (constant_lift c hx q ξ)
  have he (t : ℂ) (ht : t ≠ 0) (Y : Pair k) :
      Horizontal c (fun _ => q) x ξ t Y ↔ Y = matrix c x q ξ t := by
    rw [horizontal_iff c hx hz ξ ht,hl]
  refine ⟨fun t => matrix_hol c ((x,q),ξ,t) hx,he,?_⟩
  have h₀ : ContinuousAt (matrix c x q ξ) 0 := by
    rw [← hl]
    exact (lift_hol c _ x ξ 0).continuousAt
  exact residual_comparison V i hz h ξ _ h₀ (fun t ht => (he t ht _).mpr rfl)

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
