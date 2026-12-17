import ComplexFiberBundle.Geometry.HodgeVariation.NearbyFiberIsomorphisms
import ComplexFiberBundle.Geometry.HodgeVariation.ShrinkCentralAction

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff Classical
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing SurfaceMarking.MarkedOrbit
namespace ProductComparison

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι : Type} {D : CurveDisks X ι}


def automorphisms (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Subgroup (X ≃ₜ X) where
  carrier := {f | HolomorphicMap f ∧ HolomorphicMap f.symm}
  mul_mem' := fun ha hb => ⟨MarkedMaps.hol_trans hb.1 ha.1,MarkedMaps.hol_trans ha.2 hb.2⟩
  one_mem' := ⟨MarkedMaps.hol_refl X,MarkedMaps.hol_refl X⟩
  inv_mem' := fun ha => ⟨ha.2,ha.1⟩

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {κ : Type} {M : Cover D B κ} (R : M.Embeddings)

def intoBase (t : B → B) (u : R.base) : R.base :=
  if h : t u.val ∈ R.V then ⟨t u.val,h⟩ else R.origin

theorem intoBase_near [CompleteSpace B] {t : B → B} (ht : AnalyticAt ℂ t 0) (h₀ : t 0 = 0) :
    ∀ᶠ u in 𝓝 R.origin, (intoBase R t u).val = t u.val ∧ ContinuousAt (intoBase R t) u := by
  have hV : t 0 ∈ R.V := h₀.symm ▸ R.zero
  have hm : ∀ᶠ u in 𝓝 R.origin, t u.val ∈ R.V :=
    (continuous_subtype_val.continuousAt (x := R.origin)).eventually
      (ht.continuousAt.eventually (R.op.mem_nhds hV))
  have h : ∀ᶠ u in 𝓝 R.origin, (intoBase R t u).val = t u.val := by
    filter_upwards [hm] with u hu
    simp only [intoBase,dite_eq_left hu]
  filter_upwards [h,eventually_eventually_nhds.mpr h,
    (continuous_subtype_val.continuousAt (x := R.origin)).eventually ht.eventually_analyticAt]
    with u hu hv hc
  refine ⟨hu,?_⟩
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  exact (hc.continuousAt.comp (f := Subtype.val) continuous_subtype_val.continuousAt).congr_of_eventuallyEq hv

theorem continuous_near [CompleteSpace B] {t : B → B} {e : B → X ≃ₜ X} {z : X} {i j : κ}
    (h : Corresponds (R.chart i) (R.chart j) t e z) (ht : AnalyticAt ℂ t 0)
    (he : ContinuousAt (fun q : B × X => e q.1 q.2) (0,z)) :
    ∀ᶠ q : B × X in 𝓝 (0,z), ContinuousAt (fun p : B × X => e p.1 p.2) q := by
  obtain ⟨h₁,h₂,⟨a,ha,ha'⟩,_⟩ := h
  have hm : ContinuousAt (fun q : B × X => (t q.1,e q.1 q.2)) (0,z) :=
    (ht.continuousAt.comp (f := Prod.fst) (x := (0,z)) continuousAt_fst).prodMk he
  let g := fun q : B × X => (t q.1,a (R.chart i q))
  have hk : ∀ᶠ q : B × X in 𝓝 (0,z),
      g q ∈ (R.chart j).target ∧ ((R.chart j).symm (g q)).2 = e q.1 q.2 := by
    filter_upwards [ha',hm.eventually ((R.chart j).open_source.mem_nhds h₂)] with q hq hm'
    have heq : g q = R.chart j (t q.1,e q.1 q.2) :=
      Prod.ext (R.chart_fst j (t q.1,e q.1 q.2)).symm hq.symm
    rw [heq,(R.chart j).left_inv hm']
    exact ⟨(R.chart j).map_source hm',rfl⟩
  filter_upwards [hk,eventually_eventually_nhds.mpr hk,(R.chart i).open_source.mem_nhds h₁,
    (R.chart i |>.continuousAt h₁).eventually ha.eventually_analyticAt,
    (continuousAt_fst (p := ((0:B),z))).eventually ht.eventually_analyticAt] with q hq hx hi ha₁ hb
  have hg : ContinuousAt g q := (hb.continuousAt.comp continuousAt_fst).prodMk
    (ha₁.continuousAt.comp ((R.chart i).continuousAt hi))
  exact (((R.chart j).continuousAt_symm hq.1).comp hg).snd.congr_of_eventuallyEq
    (hx.mono fun _ hv => hv.2.symm)

variable [T2Space X] [CompactSpace X] [Fintype ι]
  {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
  (E : P.cover.Embeddings) {g : ℕ}

set_option maxHeartbeats 2400000
theorem automorphism_extension
    (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k)))
    (f : ↥(automorphisms X)) :
    ∃ (d : E.base → E.base) (p : E.base → X ≃ₜ X),
      d E.origin = E.origin ∧ p E.origin = f.val ∧
      (∀ x, ContinuousAt (fun q : E.base × X => p q.1 q.2) (E.origin,x)) ∧
      (∀ x, ContinuousAt (fun q : E.base × X => (p q.1).symm q.2) (E.origin,x)) ∧
      ∀ᶠ u in 𝓝 E.origin, ContinuousAt d u ∧
        (∀ x, ContinuousAt (fun q : E.base × X => p q.1 q.2) (u,x)) ∧
        HolomorphicMap (liftMap E E u (d u) (p u)) ∧
        HolomorphicMap (liftMap E E u (d u) (p u)).symm := by
  obtain ⟨t,e,h₀,ht,he,hc,hi,hp⟩ := compare_products E h hg h2 L hL E.relativeCover rfl
    (fun _ => rfl) P.cover.op P.cover.all f.val f.property.1 f.property.2
  have hd := intoBase_near E ht h₀
  refine ⟨intoBase E t,fun u => e u.val,Subtype.ext (hd.self_of_nhds.1.trans h₀),he,?_,?_,?_⟩
  · intro x
    exact (hc x).comp (x := (E.origin,x)) (f := fun q : E.base × X => (q.1.val,q.2))
      (continuous_fst.subtype_val.prodMk continuous_snd).continuousAt
  · intro x
    exact (hi x).comp (x := (E.origin,x)) (f := fun q : E.base × X => (q.1.val,q.2))
      (continuous_fst.subtype_val.prodMk continuous_snd).continuousAt
  · have hq := equivalence_near E E ht.continuousAt hc hi (by
      intro x
      obtain ⟨i,j,_,_,hij⟩ := hp x
      exact ⟨i,j,hij⟩)
    have hj : ∀ᶠ u in 𝓝 0, ∀ x,
        ContinuousAt (fun q : (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ) × X =>
          e q.1 q.2) (u,x) := by
      apply uniform
      intro z
      obtain ⟨i,j,_,_,hij⟩ := hp z
      exact continuous_near E (i := i) (j := j) hij ht (hc z)
    filter_upwards [hd,(continuous_subtype_val.continuousAt (x := E.origin)).eventually
      (hq.and hj)] with u hu he'
    refine ⟨hu.2,fun x => ?_,he'.1 u _ rfl hu.1⟩
    exact (he'.2 x).comp (x := (u,x)) (f := fun q : E.base × X => (q.1.val,q.2))
      (continuous_fst.subtype_val.prodMk continuous_snd).continuousAt

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
