import ComplexFiberBundle.Geometry.PeriodMaps.PeriodProductGerms

noncomputable section
open Set Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] (g : T → S) (t : T)

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  (g' : U → S) (u : U) (h : U → T) (ht : h u = t)
  (hh : ∀ᶠ z in 𝓝 u, DifferentiableAt ℂ h z)
  (he : ∀ᶠ z in 𝓝 u, g' z = g (h z))

include ht hh in
theorem test_tendsto : Tendsto h (𝓝 u) (𝓝 t) := by
  rw [← ht]
  exact hh.self_of_nhds.continuousAt

/-- Precomposition on holomorphic vector germs in a fixed frame. -/
def pullVector {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (ht : h u = t) (hh : ∀ᶠ z in 𝓝 u, DifferentiableAt ℂ h z) :
    ↥(vectorGerms t M) →+ ↥(vectorGerms u M) where
  toFun a := ⟨a.val.compTendsto h (test_tendsto t u h ht hh), by
    obtain ⟨v,ev,hv⟩ := a.property
    rw [← ev]
    refine ⟨v ∘ h,rfl,?_⟩
    filter_upwards [hh,(test_tendsto t u h ht hh).eventually hv] with z hz hvz
    exact hvz.comp z hz⟩
  map_zero' := rfl
  map_add' a b := by
    obtain ⟨v,ev,_⟩ := a.property
    obtain ⟨w,ew,_⟩ := b.property
    apply Subtype.ext
    change (a.val + b.val).compTendsto h (test_tendsto t u h ht hh) =
      a.val.compTendsto h (test_tendsto t u h ht hh) +
      b.val.compTendsto h (test_tendsto t u h ht hh)
    rw [← ev,← ew]
    rfl

/-- Precomposition is defined for commutative squares of base germs.
This allows independent chart extensions off the domains of test charts. -/
def pullOrbit (ht : h u = t) (hh : ∀ᶠ z in 𝓝 u, DifferentiableAt ℂ h z)
    (he : ∀ᶠ z in 𝓝 u, g' z = g (h z)) (a : V.OrbitGerm g t) : V.OrbitGerm g' u :=
  ⟨a.val.compTendsto h (test_tendsto t u h ht hh), by
    obtain ⟨y,ey,hy⟩ := a.property
    rw [ey]
    refine ⟨y ∘ h,rfl,?_⟩
    filter_upwards [hh,he,(test_tendsto t u h ht hh).eventually hy] with z hz ez hyz
    exact ⟨⟨hyz.1.1.comp hz.continuousAt,fun i e hi he' =>
      (hyz.1.2 i e hi he').comp z hz⟩,hyz.2.trans ez.symm⟩⟩

def pullProduct (ht : h u = t) (hh : ∀ᶠ z in 𝓝 u, DifferentiableAt ℂ h z)
    (he : ∀ᶠ z in 𝓝 u, g' z = g (h z)) (p : V.ProductGerm g t) : V.ProductGerm g' u :=
  ⟨p.val.compTendsto h (test_tendsto t u h ht hh), by
    obtain ⟨x,ex,hx⟩ := p.property
    rw [ex]
    refine ⟨x ∘ h,rfl,?_⟩
    filter_upwards [hh,he,(test_tendsto t u h ht hh).eventually hx] with z hz ez hxz
    refine ⟨fun i hi => ?_,hxz.2.trans ez.symm⟩
    obtain ⟨hs,hd⟩ := hxz.1 i hi
    exact ⟨hz.continuousAt.eventually hs,hd.comp z hz⟩⟩

variable (i : I) (hi : g t ∈ (V.ch i).base.source) (hi' : g' u ∈ (V.ch i).base.source)
  (hc : ContinuousAt g t)
  (hg : ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) z)

include ht hh he in
theorem base_pull (hc : ContinuousAt g t)
    (hg : ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) z) :
    ContinuousAt g' u ∧
      ∀ᶠ z in 𝓝 u, DifferentiableAt ℂ (fun y => (V.ch i).base (g' y)) z := by
  have ht' := test_tendsto t u h ht hh
  constructor
  · have hgh : ContinuousAt (g ∘ h) u := by
      apply ContinuousAt.comp _ hh.self_of_nhds.continuousAt
      rw [ht]
      exact hc
    exact hgh.congr (he.mono fun _ e => e.symm)
  · filter_upwards [hh,he.eventually_nhds,ht'.eventually hg] with z hz ez hgz
    apply (hgz.comp z hz).congr_of_eventuallyEq
    exact ez.mono fun _ e => congrArg (V.ch i).base e

/-- Naturality of the analytic quotient map in test germs. -/
theorem projectGerm_pull (a : ↥(vectorGerms t (D k))) :
    V.pullOrbit g t g' u h ht hh he (V.projectGerm g t i hi hc hg a) =
      V.projectGerm g' u i hi' (V.base_pull g t g' u h ht hh he i hc hg).1
        (V.base_pull g t g' u h ht hh he i hc hg).2 (pullVector t u h ht hh a) := by
  obtain ⟨v,ev,_⟩ := a.property
  apply Subtype.ext
  let q := fun s w => orbitMap V.fiber ((V.ch i).coord.symm ((V.ch i).base s,w))
  change (Germ.map₂ q (Germ.ofFun g) a.val).compTendsto h (test_tendsto t u h ht hh) =
    Germ.map₂ q (Germ.ofFun g') (a.val.compTendsto h (test_tendsto t u h ht hh))
  rw [← ev]
  change Germ.ofFun (l := 𝓝 u) (fun z => q (g (h z)) (v (h z))) =
    Germ.ofFun (fun z => q (g' z) (v (h z)))
  apply Germ.coe_eq.mpr
  filter_upwards [he] with z ez
  rw [ez]

/-- The product splitting commutes with reparametrization. -/
theorem productGermEquiv_pull (p : V.ProductGerm g t) :
    V.productGermEquiv g' u i hi' (V.pullProduct g t g' u h ht hh he p) =
      (pullVector t u h ht hh (V.productGermEquiv g t i hi p).1,
        V.pullOrbit g t g' u h ht hh he (V.productGermEquiv g t i hi p).2) := by
  obtain ⟨x,ex,_⟩ := p.property
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change Germ.map (V.fCoordinate i) (p.val.compTendsto h (test_tendsto t u h ht hh)) =
      (Germ.map (V.fCoordinate i) p.val).compTendsto h (test_tendsto t u h ht hh)
    rw [ex]
    rfl
  · change Germ.map LPoint.base (p.val.compTendsto h (test_tendsto t u h ht hh)) =
      (Germ.map LPoint.base p.val).compTendsto h (test_tendsto t u h ht hh)
    rw [ex]
    rfl

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
end
