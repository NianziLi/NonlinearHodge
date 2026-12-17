import ComplexFiberBundle.Algebra.LieGroups.PolynomialChartCover
import ComplexFiberBundle.Algebra.LieGroups.ReductiveUniversalCoverProduct
import ComplexFiberBundle.Algebra.LieGroups.DerivedAdjointPolynomialMap
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCoveringGroup
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCoveringHom
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology Pointwise Classical
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie
open NonlinearHodge NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open Suspension (locPathConnected_of_covering)

namespace ComplexFiberBundle.Algebra.LieGroups

set_option maxHeartbeats 2400000

/- Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv 2602.13838v3,
proof of Lemma 3.23 near line 1455. The reductive presentation and the
actual commutator subgroup agree with reductiveUniversalCoverProduct.
We construct the second projection of the covering decomposition by lifting
through the finite central presentation and then through the derived cover.
This also handles arbitrary topological universal covering homomorphisms.
The finiteness assertion cited there as Theorem 7.1 is supplied by the
polynomial coordinates of the semisimple adjoint representation. -/

private lemma identityComponentOfCenter (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∃ Z : Subgroup G, (Z : Set G) = connectedComponentIn (Subgroup.center G : Set G) 1 := by
  let H := Subgroup.center G
  let C := connectedComponent (1 : H)
  have hc : IsPreconnected C := isPreconnected_connectedComponent
  have h1 : (1 : H) ∈ C := mem_connectedComponent
  let K : Subgroup H :=
    { carrier := C
      one_mem' := h1
      mul_mem' := by
        intro x y hx hy
        have hp : IsPreconnected ((fun z : H × H => z.1 * z.2) '' (C ×ˢ C)) :=
          (hc.prod hc).image _ (continuous_fst.mul continuous_snd).continuousOn
        have hm : (1 : H) ∈ (fun z : H × H => z.1 * z.2) '' (C ×ˢ C) :=
          ⟨(1,1), ⟨h1,h1⟩, one_mul _⟩
        exact hp.subset_connectedComponent hm ⟨(x,y), ⟨hx,hy⟩, rfl⟩
      inv_mem' := by
        intro x hx
        have hi : IsPreconnected ((fun z : H => z⁻¹) '' C) :=
          hc.image _ continuous_inv.continuousOn
        have hm : (1 : H) ∈ (fun z : H => z⁻¹) '' C := ⟨1,h1,inv_one⟩
        exact hi.subset_connectedComponent hm ⟨x,hx,rfl⟩ }
  refine ⟨K.map H.subtype, ?_⟩
  change (Subtype.val : H → G) '' connectedComponent (1 : H) =
    connectedComponentIn (H : Set G) (1 : G)
  simp only [connectedComponentIn, dif_pos (show (1 : G) ∈ (H : Set G) from H.one_mem)] <;> rfl

private lemma subgroupAllOfNeighborhood
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [ConnectedSpace X]
    (K : Subgroup X) (h : ∀ᶠ x in 𝓝 (1 : X), x ∈ K) : ∀ x, x ∈ K := by
  have hloc (x : X) : ∀ᶠ y in 𝓝 x, y ∈ K ↔ x ∈ K := by
    have hc : Continuous (fun y : X => x⁻¹ * y) := continuous_const.mul continuous_id
    have ht : Tendsto (fun y : X => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      simpa only [inv_mul_cancel] using hc.tendsto x
    filter_upwards [ht.eventually h] with y hy
    constructor
    · intro hy'
      have hm := K.mul_mem hy' (K.inv_mem hy)
      simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using hm
    · intro hx
      have hm := K.mul_mem hx hy
      simpa only [mul_inv_cancel_left] using hm
  have ho : IsOpen (K : Set X) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hloc x] with y hy
    exact hy.mpr hx
  have hc : IsOpen (K : Set X)ᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hloc x] with y hy
    exact fun hm => hx (hy.mp hm)
  intro x
  by_contra hx
  have hsub : (univ : Set X) ⊆ (K : Set X) ∪ (K : Set X)ᶜ :=
    fun y _ => Classical.em (y ∈ K)
  obtain ⟨y, hy⟩ := isPreconnected_univ (K : Set X) (K : Set X)ᶜ ho hc hsub
    ⟨1, mem_univ _, K.one_mem⟩ ⟨x, mem_univ _, hx⟩
  simp only [mem_inter_iff, mem_compl_iff, mem_univ, true_and] at hy
  exact hy.2 hy.1

/-- A finite-kernel open quotient of a Hausdorff topological group is a
covering. The translates of the small neighborhood are separated using
the finite set of nonidentity elements of its kernel. -/
private lemma finiteQuotientCover
    {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Group G] [TopologicalSpace G] (q : H →* G)
    (hs : Surjective q) (hc : Continuous q) (ho : IsOpenMap q)
    (hf : Finite q.ker) : IsCoveringMap q := by
  letI : Finite q.ker := hf
  have horbit (x y : H) : q x = q y ↔ x ∈ MulAction.orbit q.ker y := by
    constructor
    · intro h
      refine ⟨⟨x * y⁻¹, ?_⟩, ?_⟩
      · change q (x * y⁻¹) = 1
        rw [map_mul, map_inv, h, mul_inv_cancel]
      · change x * y⁻¹ * y = x
        exact inv_mul_cancel_right _ _
    · rintro ⟨g, rfl⟩
      change q (g.val * y) = q y
      rw [map_mul, show q g.val = 1 from g.property, one_mul]
  have hsmall (x : H) : ∃ U ∈ 𝓝 x, ∀ g : q.ker, (g • U ∩ U).Nonempty → g = 1 := by
    have hb : ((q.ker : Set H) \ {1}).Finite :=
      (Set.finite_coe_iff.mp hf).subset (fun _ h => h.1)
    have hn : ((q.ker : Set H) \ {1})ᶜ ∈ 𝓝 (1 : H) :=
      hb.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    have hd : Continuous (fun z : H × H => z.1 * z.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    have ht : Tendsto (fun z : H × H => z.1 * z.2⁻¹) (𝓝 (x,x)) (𝓝 1) := by
      simpa only [mul_inv_cancel] using hd.tendsto (x,x)
    have hN : {z : H × H | z.1 * z.2⁻¹ ∈ ((q.ker : Set H) \ {1})ᶜ} ∈
        𝓝 (x,x) := ht hn
    rw [nhds_prod_eq] at hN
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hN
    refine ⟨A ∩ B, inter_mem hA hB, ?_⟩
    intro g
    rintro ⟨_, ⟨y, hy, rfl⟩, hgy⟩
    have hm : (g.val * y) * y⁻¹ ∈ ((q.ker : Set H) \ {1})ᶜ :=
      hAB (show (g • y,y) ∈ A ×ˢ B from ⟨hgy.1,hy.2⟩)
    rw [mul_inv_cancel_right] at hm
    apply Subtype.ext
    change g.val = 1
    by_contra he
    exact hm ⟨g.property,he⟩
  apply IsQuotientCoveringMap.isCoveringMap (G := ↥q.ker)
  refine ⟨ho.isQuotientMap hc hs, ⟨?_⟩, ?_, ?_⟩
  · intro k
    change Continuous (fun x : H => k.val * x)
    exact continuous_const.mul continuous_id
  · intro x y
    exact horbit x y
  · intro x
    obtain ⟨U, hU, hsep⟩ := hsmall x
    refine ⟨U, hU, ?_⟩
    intro k hk
    exact hsep k hk

section Lifts

variable {X Y Z : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [ConnectedSpace X] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [Group Z] [TopologicalSpace Z]

private lemma basedLiftMul (q : Y →* Z) (hq : IsCoveringMap q)
    (m : X →* Z) (a : X → Y) (ha : Continuous a) (ha1 : a 1 = 1)
    (he : ∀ x, q (a x) = m x) : ∀ x y, a (x * y) = a x * a y := by
  have hl : Continuous (fun z : X × X => a (z.1 * z.2)) :=
    ha.comp (continuous_fst.mul continuous_snd)
  have hr : Continuous (fun z : X × X => a z.1 * a z.2) :=
    (ha.comp continuous_fst).mul (ha.comp continuous_snd)
  have eq : q ∘ (fun z : X × X => a (z.1 * z.2)) =
      q ∘ (fun z : X × X => a z.1 * a z.2) := by
    funext z
    change q (a (z.1 * z.2)) = q (a z.1 * a z.2)
    rw [he, map_mul, map_mul, he, he]
  have h := hq.eq_of_comp_eq hl hr eq (1,1) (by simp only [one_mul, ha1])
  exact fun x y => congrFun h (x,y)

private lemma liftContinuousHom [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (q : Y →* Z) (hq : IsCoveringMap q) (m : X →* Z) (hm : Continuous m) :
    ∃ a : X →* Y, Continuous a ∧ ∀ x, q (a x) = m x := by
  let f : ContinuousMap X Z := ⟨m,hm⟩
  have h1 : q 1 = f 1 := q.map_one.trans m.map_one.symm
  obtain ⟨a, ⟨ha1, he⟩, _⟩ := hq.existsUnique_continuousMap_lifts f 1 1 h1
  have h (x : X) : q (a x) = m x := congrFun he x
  exact ⟨{ toFun := a, map_one' := ha1,
           map_mul' := basedLiftMul q hq m a a.continuous ha1 h }, a.continuous, h⟩

end Lifts

/-- The projection onto the derived cover is a left inverse to the based lift.
On commutators the first projection is trivial, so uniqueness of lifts also
identifies each commutator with its projection back into the derived factor. -/
private lemma derivedProjection
    {T S G V W : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    [T2Space T] [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [SimplyConnectedSpace V]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W]
    (q : T × S →* G) (hs : Surjective q) (hc : Continuous q)
    (ho : IsOpenMap q) (hf : Finite q.ker)
    (D : Subgroup G)
    (hD : D = Subgroup.closure {z : G | ∃ x y : G, x * y * x⁻¹ * y⁻¹ = z})
    (hn : ∀ᶠ s in 𝓝 (1 : S), q (1,s) ∈ D)
    (qG : W →* G) (hG : IsCoveringMap qG)
    (qD : V →* D) (hDcov : IsCoveringMap qD)
    (j : V →* W) (hj : Continuous j) (hj' : ∀ v, qG (j v) = (qD v : G)) :
    Injective j ∧ MatrixLie.words W ≤ j.range := by
  have hcov := finiteQuotientCover q hs hc ho hf
  obtain ⟨a, hca, ha⟩ := liftContinuousHom q hcov qG hG.continuous
  let ι := q.comp (MonoidHom.inr T S)
  have hd : D ≤ ι.range := by
    rw [hD, Subgroup.closure_le]
    rintro _ ⟨x,y,rfl⟩
    obtain ⟨⟨t,s⟩,rfl⟩ := hs x
    obtain ⟨⟨t',s'⟩,rfl⟩ := hs y
    refine ⟨s * s' * s⁻¹ * s'⁻¹, ?_⟩
    change q (1,s * s' * s⁻¹ * s'⁻¹) =
      q (t,s) * q (t',s') * (q (t,s))⁻¹ * (q (t',s'))⁻¹
    simp only [← map_inv q, ← map_mul q]
    apply congrArg q
    apply Prod.ext
    · change (1 : T) = t * t' * t⁻¹ * t'⁻¹
      rw [mul_comm t t', mul_inv_cancel_right, mul_inv_cancel]
    · rfl
  let t := (MonoidHom.fst T S).comp (a.comp j)
  have ht : ∀ v, (a (j v)).1 = 1 := by
    let P := Prod.fst '' (q.ker : Set (T × S))
    have hP : P.Finite := (Set.finite_coe_iff.mp hf).image Prod.fst
    have hmem (v : V) : t v ∈ P := by
      obtain ⟨s, hs'⟩ := hd (qD v).property
      have he : q (a (j v)) = q (1,s) :=
        (ha (j v)).trans ((hj' v).trans hs'.symm)
      refine ⟨a (j v) * (1,s)⁻¹, ?_, ?_⟩
      · change q (a (j v) * (1,s)⁻¹) = 1
        rw [map_mul, map_inv, he, mul_inv_cancel]
      · change (a (j v)).1 * (1 : T)⁻¹ = (a (j v)).1
        rw [inv_one, mul_one]
    have hbad : (P \ {1}).Finite := hP.subset (fun _ h => h.1)
    have hN : (P \ {1})ᶜ ∈ 𝓝 (t 1) :=
      hbad.isClosed.isOpen_compl.mem_nhds (fun h => h.2 t.map_one)
    have hct : Continuous t := (hca.comp hj).fst
    have hK : ∀ᶠ v in 𝓝 (1 : V), v ∈ t.ker := by
      filter_upwards [hct.continuousAt hN] with v hv
      change t v = 1
      by_contra hne
      exact hv ⟨hmem v,hne⟩
    exact subgroupAllOfNeighborhood t.ker hK
  let r := ι.comp ((MonoidHom.snd T S).comp a)
  have hnear : Tendsto (fun w => (a w).2) (𝓝 (1 : W)) (𝓝 (1 : S)) := by
    have h := hca.snd.tendsto (1 : W)
    rw [map_one] at h
    exact h
  have hr : ∀ w, r w ∈ D :=
    subgroupAllOfNeighborhood (D.comap r) (hnear.eventually hn)
  let R := r.codRestrict D hr
  have hcr : Continuous r := hc.comp (continuous_const.prodMk hca.snd)
  have hcR : Continuous R := hcr.subtype_mk hr
  obtain ⟨b, hcb, hb⟩ := liftContinuousHom qD hDcov R hcR
  have hfix (v : V) : R (j v) = qD v := by
    apply Subtype.ext
    change q (1,(a (j v)).2) = (qD v : G)
    rw [← ht v]
    exact (ha (j v)).trans (hj' v)
  have hcomp : qD ∘ (fun v => b (j v)) = qD ∘ id := by
    funext v
    exact (hb (j v)).trans (hfix v)
  have hsec := hDcov.eq_of_comp_eq (hcb.comp hj) continuous_id hcomp
    (1 : V) (by simp)
  constructor
  · intro v w hvw
    exact (congrFun hsec v).symm.trans ((congrArg b hvw).trans (congrFun hsec w))
  · let c : W × W → W := fun z => z.1 * z.2 * z.1⁻¹ * z.2⁻¹
    have hcc : Continuous c :=
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
    have hfirst (z : W × W) : (a (c z)).1 = 1 := by
      let p := (MonoidHom.fst T S).comp a
      change p (z.1 * z.2 * z.1⁻¹ * z.2⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm (p z.1) (p z.2), mul_inv_cancel_right, mul_inv_cancel]
    have heq : qG ∘ (fun z => j (b (c z))) = qG ∘ c := by
      funext z
      change qG (j (b (c z))) = qG (c z)
      rw [hj', hb]
      change q (1,(a (c z)).2) = qG (c z)
      rw [← hfirst z]
      exact ha (c z)
    have he := hG.eq_of_comp_eq (hj.comp (hcb.comp hcc)) hcc heq
      (1,1) (by simp [c])
    change Subgroup.closure {z : W | ∃ x y : W, x * y * x⁻¹ * y⁻¹ = z} ≤ j.range
    rw [Subgroup.closure_le]
    rintro _ ⟨x,y,rfl⟩
    exact ⟨b (c (x,y)), congrFun he (x,y)⟩

private lemma pointMapContinuousNear
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace F G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Subgroup G) (d : IdentityChart D E)
    (h : ContDiffAt ℂ ⊤ (fun v => chartAt F (1 : G) (D.subtype (d.pt v))) 0) :
    ∀ᶠ v in 𝓝 (0 : E), ContinuousAt d.pt v := by
  let e := chartAt F (1 : G)
  let P : E → G := fun v => (d.pt v : G)
  have ht : Tendsto P (𝓝 0) (𝓝 1) :=
    (continuous_subtype_val.tendsto (1 : D)).comp d.toOne
  have hs : ∀ᶠ v in 𝓝 (0 : E), P v ∈ e.source :=
    ht (e.open_source.mem_nhds (mem_chart_source F (1 : G)))
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp hs
  have h1 : ContDiffAt ℂ 1 (fun v => e (P v)) 0 := h.of_le le_top
  have hc : ∀ᶠ v in 𝓝 (0 : E), ContDiffAt ℂ 1 (fun w => e (P w)) v := by
    apply h1.eventually <;> simp
  filter_upwards [ho.mem_nhds h0, hc] with v hv hcv
  have he : ContinuousAt (fun w => e.symm (e (P w))) v :=
    Filter.Tendsto.comp (e.symm.continuousAt (e.map_source (hU hv))) hcv.continuousAt
  have hp : ContinuousAt P v := by
    apply he.congr
    filter_upwards [ho.mem_nhds hv] with w hw
    exact e.left_inv (hU hw)
  change Tendsto d.pt (𝓝 v) (𝓝 (d.pt v))
  rw [tendsto_subtype_rng]
  exact hp

open NormedSpace in
/-- In the ordinary unit coordinates of the pointwise complex algebra, the
chosen torus parameter is the algebra exponential. The specification of
`torusChart` identifies the actual function, and its analyticity and identity
differential give a holomorphic local coordinate at the identity. Thus the
quotient regularity below is expressed in genuine complex coordinates. -/
theorem torusExponentialInUnitCoordinates (r : ℕ) :
    let e := fun x : Fin r → ℂ => (complexTorusExponential x : Fin r → ℂ)
    e = NormedSpace.exp ∧ (∀ x, AnalyticAt ℂ e x) ∧
      HasStrictFDerivAt e (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0 := by
  let e := fun x : Fin r → ℂ => (complexTorusExponential x : Fin r → ℂ)
  have he : e = NormedSpace.exp := by
    funext x
    exact (IdentityChart.torusChart (Fin r → ℂ)).choose_spec.1 x
  refine ⟨he, ?_⟩
  change (∀ x, AnalyticAt ℂ e x) ∧
    HasStrictFDerivAt e (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0
  rw [he]
  exact ⟨fun x => exp_analytic (𝕂 := ℂ) x,
    expSmooth.contDiffAt.hasStrictFDerivAt expDifferential (by simp)⟩

universe u

/-- For the connected complex reductive presentation, every based lift of
its derived universal covering is injective. Its covering kernel is the
finite fundamental group, and intersecting the ambient covering kernel
with the lifted derived subgroup gives exactly the image of this kernel. -/
theorem finiteDerivedCoverKernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [ChartedSpace F G] [LieGroup 𝓘(ℂ,F) ⊤ G]
    {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E S] [LieGroup 𝓘(ℂ,E) ⊤ S]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (r : ℕ) (i : L ≃ₗ[ℂ] E)
    (hbracket : (originChart E S).Models i)
    (hr : LieAlgebra.radical ℂ L = ⊥)
    (q : (Fin r → ℂ)ˣ × S →* G)
    (hq : Surjective q ∧ Continuous q ∧ IsOpenMap q ∧ Finite q.ker ∧
      (∀ y : (Fin r → ℂ)ˣ × S, q y = 1 →
        ∀ x : (Fin r → ℂ)ˣ × S, y * x = x * y) ∧
      ContDiffAt ℂ ⊤ (fun p : (Fin r → ℂ) × E =>
        chartAt F (1 : G)
          (q (complexTorusExponential p.1,(originChart E S).pt p.2))) 0)
    {V W : Type u} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [SimplyConnectedSpace V] [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [SimplyConnectedSpace W]
    (qG : W →* G) (hG : IsCoveringMap qG)
    (qD : V →* MatrixLie.words G) (hDcov : IsCoveringMap qD)
    (j : V → W) (hj : Continuous j) (hj1 : j 1 = 1)
    (hlift : ∀ v, qG (j v) = (qD v : G)) :
    Injective j ∧
    Nonempty (qD.ker ≃* FundamentalGroup (MatrixLie.words G) 1) ∧
    Finite qD.ker ∧ Finite (FundamentalGroup (MatrixLie.words G) 1) ∧
    ((qG.ker : Set W) ∩ (MatrixLie.words W : Set W)) ⊆
      (qG.ker : Set W) ∩ range j ∧
    (qG.ker : Set W) ∩ range j = j '' (qD.ker : Set V) := by
  let D := MatrixLie.words G
  let c := originChart E S
  obtain ⟨Z, hZ⟩ := identityComponentOfCenter G
  obtain ⟨hD, hconn, ⟨g, d, hpt, had, _⟩, _⟩ :=
    reductiveUniversalCoverProduct.{_, _, 0, 0, 0, 0, 0, 0, _, _, _}
      (F := F) r i hbracket hr q hq Z hZ
  letI : ConnectedSpace D := isConnected_iff_connectedSpace.mp hconn
  have hn : ∀ᶠ s in 𝓝 (1 : S), q (1,s) ∈ D := by
    have hzero : complexTorusExponential (0 : Fin r → ℂ) = 1 := by
      apply Units.ext
      change (complexTorusExponential (0 : Fin r → ℂ) : Fin r → ℂ) = 1
      have he := congrFun (torusExponentialInUnitCoordinates r).1 (0 : Fin r → ℂ)
      exact he.trans (by rw [NormedSpace.exp_zero])
    have hp : Continuous (fun v : E => ((0 : Fin r → ℂ),v)) :=
      continuous_const.prodMk continuous_id
    have ht : Tendsto (fun s => ((0 : Fin r → ℂ),c.read s))
        (𝓝 (1 : S)) (𝓝 (0 : (Fin r → ℂ) × E)) :=
      (hp.tendsto 0).comp c.toZero
    have hslice := had.2.2.2.2.2.2.1
    filter_upwards [c.pt_read, ht.eventually hslice] with s hs hmem
    have hm : g.pt (0,c.read s) ∈ D := hmem.mpr rfl
    rw [hpt] at hm
    change q (complexTorusExponential (0 : Fin r → ℂ),c.pt (c.read s)) ∈ D at hm
    rwa [hzero, hs] at hm
  letI := NormedSpace.restrictScalars ℝ ℂ F
  letI : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace F G
  letI : LocallyPathConnectedSpace W := locPathConnected_of_covering hG
  let J : V →* W :=
    { toFun := j
      map_one' := hj1
      map_mul' := basedLiftMul qG hG (D.subtype.comp qD) j hj hj1 hlift }
  obtain ⟨hinj, hwords⟩ := derivedProjection q hq.1 hq.2.1 hq.2.2.1
    hq.2.2.2.1 D hD hn qG hG qD hDcov J hj hlift
  obtain ⟨_, _, g', d', had', _, Φ, p, hΦ, hΦd, hp, hpd, hΦ0, _, hpoly, h0⟩ :=
    derivedAdjointPolynomialMap (F := F) r i hbracket hr q hq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hchart, _, _⟩ := had'
  have hpt' := pointMapContinuousNear (F := F) D d' hchart
  have hfin : Finite qD.ker :=
    finiteKernelInIdentityCoordinates d' i.finrank_eq.symm hpt' Φ p hΦ hΦd hp hpd
      hΦ0 hpoly h0 qD hDcov
  obtain ⟨s, _, _, hs⟩ := coveringSectionNear hDcov (1 : V)
  rw [map_one] at hs
  have hnear : ∀ᶠ x in 𝓝 (1 : D), x ∈ qD.range := by
    filter_upwards [hs] with x hx
    exact ⟨s x,hx⟩
  have honto : Surjective qD := subgroupAllOfNeighborhood qD.range hnear
  let e : FundamentalGroup D 1 ≃* qD.ker :=
    fundamentalGroupEquivCoverKernel qD hDcov honto
  have hπ : Finite (FundamentalGroup D 1) := by
    letI : Finite qD.ker := hfin
    exact Finite.of_injective e e.injective
  refine ⟨hinj, ⟨e.symm⟩, hfin, hπ, ?_, ?_⟩
  · intro w hw
    exact ⟨hw.1, hwords hw.2⟩
  · apply Set.ext
    intro w
    constructor
    · rintro ⟨hw, v, rfl⟩
      refine ⟨v, ?_, rfl⟩
      change qD v = 1
      apply Subtype.ext
      exact (hlift v).symm.trans hw
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, v, rfl⟩
      change qG (j v) = 1
      rw [hlift, show qD v = 1 from hv] <;> rfl

end ComplexFiberBundle.Algebra.LieGroups

end