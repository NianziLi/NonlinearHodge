import ComplexFiberBundle.Algebra.LieAlgebras.CentralQuotientCharts
import Mathlib.Topology.Algebra.Group.Units

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, §2, definition
immediately preceding the lemma labelled `lem:reductive_finite_split`,
and the proof of Lemma 3.23 near line 1455.

The paper defines connected complex reductivity by a finite central
quotient of (ℂˣ)^r times a semisimple complex Lie group S. Here the
quotient is presented by q. Continuity, surjectivity and openness express
the quotient topology. Indeed the saturation of an open set is a union
of its translates by the kernel. The quotient chart is constructed below.

The chart c and its holomorphic group operations describe S. The map i
identifies its conjugation bracket with the bracket of L, whose radical
vanishes. No global faithfulness of the adjoint representation or
simple connectedness of S is required. Perfectness and local generation
by commutators are proved in SemisimpleCoordinates.

The subgroup is algebraically generated. Its chart is constructed on
the actual subgroup with its subspace topology. The local slice,
inclusion differential and bracket identities identify its tangent Lie
algebra with the derived algebra in the quotient coordinates.
-/

noncomputable section

open Set Filter NormedSpace
open scoped Topology ContDiff

set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieAlgebras

open MatrixLie IdentityChart

variable {G S T : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ConnectedSpace G]
  [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
  [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem quotientExponential
    (t : IdentityChart T A) (c : IdentityChart S E)
    (g : IdentityChart G (A × E)) (q : T × S →* G)
    (hq : Continuous q)
    (hp : ∀ x, g.pt x = q (t.pt x.1,c.pt x.2))
    (ht : ∀ x y, t.pt (x+y) = t.pt x * t.pt y)
    (Y : E → S) (hy : c.Exponential Y) :
    g.Exponential (fun x => q (t.pt x.1,Y x.2)) := by
  let X : A × E → G := fun x => q (t.pt x.1,Y x.2)
  let P := ContinuousLinearMap.fst ℂ A E
  let Q := ContinuousLinearMap.snd ℂ A E
  have tf : Tendsto P (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using P.continuous.tendsto 0
  have ts : Tendsto Q (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using Q.continuous.tendsto 0
  have ty : Tendsto Y (𝓝 0) (𝓝 1) := by
    simpa only [hy.zero] using hy.cont.tendsto
  have tq : Tendsto q (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using hq.tendsto 1
  have hx0 : X 0 = 1 := by
    change q (t.pt 0,Y 0) = 1
    rw [t.pt_zero,hy.zero]
    exact map_one q
  have tx : Tendsto X (𝓝 0) (𝓝 1) :=
    tq.comp ((t.toOne.comp tf).prodMk_nhds (ty.comp ts))
  have he : (fun v => g.read (X v)) =ᶠ[𝓝 0]
      fun v : A × E => (v.1,c.read (Y v.2)) := by
    have tm : Tendsto (fun v : A × E => (v.1,c.read (Y v.2)))
        (𝓝 0) (𝓝 0) := tf.prodMk_nhds (c.toZero.comp (ty.comp ts))
    filter_upwards [tm.eventually g.read_pt,(ty.comp ts).eventually c.pt_read]
      with v hv hv'
    change c.pt (c.read (Y v.2)) = Y v.2 at hv'
    have h : g.pt (v.1,c.read (Y v.2)) = X v := by
      rw [hp]
      change q (t.pt v.1,c.pt (c.read (Y v.2))) = q (t.pt v.1,Y v.2)
      exact congrArg (fun b => q (t.pt v.1,b)) hv'
    exact (congrArg g.read h).symm.trans hv
  refine ⟨hx0,?_,?_,?_,?_⟩
  · intro v a b
    change q (t.pt ((a+b) • v.1),Y ((a+b) • v.2)) =
      q (t.pt (a • v.1),Y (a • v.2)) * q (t.pt (b • v.1),Y (b • v.2))
    rw [← map_mul]
    apply congrArg q
    apply Prod.ext
    · change t.pt ((a+b) • v.1) = t.pt (a • v.1) * t.pt (b • v.1)
      rw [add_smul,ht]
    · exact hy.line v.2 a b
  · change Tendsto X (𝓝 0) (𝓝 (X 0))
    rwa [hx0]
  · have hP : HasFDerivAt P P 0 := P.hasFDerivAt
    have hQ : HasFDerivAt Q Q 0 := Q.hasFDerivAt
    have hdy : HasFDerivAt (fun v => c.read (Y v))
        (ContinuousLinearMap.id ℂ E) (Q 0) := by
      rw [map_zero]
      exact hy.deriv
    have hd := hP.prodMk (hdy.comp 0 hQ)
    have hi : P.prod ((ContinuousLinearMap.id ℂ E).comp Q) =
        ContinuousLinearMap.id ℂ (A × E) := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hi] at hd
    exact hd.congr_of_eventuallyEq he
  · intro U hU
    change U ∈ 𝓝 ((0 : A),(0 : E)) at hU
    rw [nhds_prod_eq] at hU
    obtain ⟨B,hB,C,hC,hBC⟩ := Filter.mem_prod_iff.mp hU
    have tf' : Tendsto (fun a => (g.read a).1) (𝓝 1) (𝓝 0) :=
      tf.comp g.toZero
    have ts' : Tendsto (fun a => (g.read a).2) (𝓝 1) (𝓝 0) :=
      ts.comp g.toZero
    filter_upwards [g.pt_read,tf' hB,(c.toOne.comp ts').eventually (hy.covers C hC)]
      with a ha hb hc
    obtain ⟨v,hv,heq⟩ := hc
    refine ⟨((g.read a).1,v),hBC ⟨hb,hv⟩,?_⟩
    change q (t.pt (g.read a).1,Y v) = a
    change Y v = c.pt (g.read a).2 at heq
    exact (congrArg (fun b => q (t.pt (g.read a).1,b)) heq).trans
      ((hp (g.read a)).symm.trans ha)

private theorem verticalDerived
    (g : IdentityChart G (A × E)) (c : IdentityChart S E)
    (h : ∀ x y, g.bracket x y = (0,c.bracket x.2 y.2))
    (hc : c.derived = ⊤) : ∀ v, v ∈ g.derived ↔ v.1 = 0 := by
  have hu : g.derived ≤ LinearMap.ker (LinearMap.fst ℂ A E) := by
    unfold derived
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    change (g.bracket x y).1 = 0
    exact congrArg Prod.fst (h x y)
  have hl : c.derived ≤ g.derived.comap (LinearMap.inr ℂ A E) := by
    unfold derived
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    change (0,c.bracket x y) ∈ g.derived
    unfold derived
    exact Submodule.subset_span ⟨(0,x),(0,y),h _ _⟩
  rw [hc] at hl
  intro v
  constructor
  · exact fun hv => hu hv
  · intro hv
    have hm : (0,v.2) ∈ g.derived :=
      hl (show v.2 ∈ (⊤ : Submodule ℂ E) from trivial)
    have he : (0,v.2) = v := Prod.ext hv.symm rfl
    exact he ▸ hm

private theorem verticalEquivalence
    {D : Subgroup G} (g : IdentityChart G (A × E))
    (d : IdentityChart D E)
    (hv : ∀ v, v ∈ g.derived ↔ v.1 = 0)
    (hb : ∀ x y, g.bracket (0,x) (0,y) = (0,d.bracket x y)) :
    ∃ e : E ≃ₗ[ℂ] g.derived,
      (∀ x, (e x : A × E) = (0,x)) ∧
      ∀ x y, (e (d.bracket x y) : A × E) = g.bracket (e x) (e y) := by
  let f : E →ₗ[ℂ] g.derived :=
    (LinearMap.inr ℂ A E).codRestrict g.derived (fun x => (hv (0,x)).mpr rfl)
  have hi : Function.Injective f := by
    intro x y h
    exact congrArg (fun z : g.derived => (z : A × E).2) h
  have hs : Function.Surjective f := by
    intro x
    refine ⟨(x : A × E).2,Subtype.ext ?_⟩
    exact Prod.ext ((hv _).mp x.property).symm rfl
  let e := LinearEquiv.ofBijective f ⟨hi,hs⟩
  have he (x : E) : (e x : A × E) = (0,x) := rfl
  refine ⟨e,he,?_⟩
  intro x y
  simp only [he,hb]

/-- The vector space underlying the algebra of the complex torus. Its
unit group is the product of r copies of the multiplicative complex group. -/
abbrev TorusSpace (r : ℕ) := Fin r → ℂ

/-- For the finite central quotient in the definition of connected complex
reductivity, the derived subgroup is the connected analytic subgroup
generated by exponentials of the bracket span. In quotient coordinates
its local equation is the vanishing of the torus coordinate. The
inclusion differential is the vertical linear inclusion, giving a
bracket-preserving equivalence onto the derived algebra. The last
clause supplies a semisimple Lie algebra model for the subgroup chart. -/
theorem derivedSubgroupLieAlgebra
    [T2Space S] [FiniteDimensional ℂ E]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (r : ℕ) (c : IdentityChart S E) (hs : c.Holomorphic)
    (i : L ≃ₗ[ℂ] E) (hi : c.Models i)
    (hr : LieAlgebra.radical ℂ L = ⊥)
    (q : (TorusSpace r)ˣ × S →* G)
    (hq : Function.Surjective q ∧ Continuous q ∧ IsOpenMap q ∧
      Finite q.ker ∧ ∀ k, q k = 1 → ∀ x, k * x = x * k) :
    let D := words G
    ∃ (t : IdentityChart (TorusSpace r)ˣ (TorusSpace r))
      (g : IdentityChart G (TorusSpace r × E)) (d : IdentityChart D E)
      (X : TorusSpace r × E → G),
      (∀ x, (t.pt x : TorusSpace r) = exp x) ∧
      (∀ x, g.pt x = q (t.pt x.1,c.pt x.2)) ∧
      g.Holomorphic ∧ d.Holomorphic ∧ g.Exponential X ∧
      (∀ x y, g.bracket x y = (0,c.bracket x.2 y.2)) ∧
      (∀ v, v ∈ g.derived ↔ v.1 = 0) ∧
      D = Subgroup.closure (X '' (g.derived : Set (TorusSpace r × E))) ∧
      IsConnected (D : Set G) ∧
      (∀ v, v ∈ g.derived ↔ ∀ z : ℂ, X (z • v) ∈ D) ∧
      (∀ᶠ v in 𝓝 (0 : TorusSpace r × E), g.pt v ∈ D ↔ v ∈ g.derived) ∧
      (∀ᶠ v in 𝓝 (0 : E), g.read (D.subtype (d.pt v)) = (0,v)) ∧
      HasFDerivAt (fun v => g.read (D.subtype (d.pt v)))
        (ContinuousLinearMap.inr ℂ (TorusSpace r) E) 0 ∧
      (∃ e : E ≃ₗ[ℂ] g.derived,
        (∀ x, (e x : TorusSpace r × E) = (0,x)) ∧
        ∀ x y, (e (d.bracket x y) : TorusSpace r × E) =
          g.bracket (e x) (e y)) ∧
      d.Models i ∧
      ∃ I : LieIdeal ℂ L, I.toSubmodule = ⊤ ∧ LieAlgebra.IsSemisimple ℂ I ∧
        ∃ k : I ≃ₗ[ℂ] E, d.Models k := by
  let D := words G
  obtain ⟨sur,hcont,hopen,hfin,_⟩ := hq
  obtain ⟨hperfect,Y,hY,hwords,I,hI,hsem,k,hk⟩ :=
    semisimpleLocal c hs i hi hr
  obtain ⟨t,hte,hta⟩ := torusChart (TorusSpace r)
  let a := productChart t c
  obtain ⟨ha,hba⟩ := productHolomorphic t c hta hs
  obtain ⟨g,hg⟩ := finiteQuotientChart a q hcont hopen hfin
  have hp (v : TorusSpace r × E) : g.pt v = q (t.pt v.1,c.pt v.2) := hg v
  obtain ⟨hgl,hgb⟩ := transfer a g q (MonoidHom.id G)
    (fun _ _ h => h) (fun y => by
      obtain ⟨x,hx⟩ := sur y
      exact ⟨x,hx.symm⟩) (Eventually.of_forall hg) ha
  have hb (x y : TorusSpace r × E) :
      g.bracket x y = (0,c.bracket x.2 y.2) :=
    (hgb x y).trans (hba x y)
  have hv := verticalDerived g c hb hperfect
  let R : S →* G := {
    toFun := fun s => q (1,s)
    map_one' := map_one q
    map_mul' := by
      intro x y
      rw [← map_mul]
      exact congrArg q (Prod.ext (one_mul (1 : (TorusSpace r)ˣ)).symm rfl) }
  have central (u : (TorusSpace r)ˣ) (b : G) : Commute (q (u,1)) b := by
    obtain ⟨⟨v,s⟩,rfl⟩ := sur b
    change q (u,1) * q (v,s) = q (v,s) * q (u,1)
    rw [← map_mul,← map_mul]
    exact congrArg q (Prod.ext (mul_comm u v) ((one_mul s).trans (mul_one s).symm))
  have factor (u : (TorusSpace r)ˣ) (s : S) : q (u,1) * R s = q (u,s) := by
    change q (u,1) * q (1,s) = q (u,s)
    rw [← map_mul]
    exact congrArg q (Prod.ext (mul_one u) (one_mul s))
  have hbound : D ≤ R.range := by
    apply words_le_of_central_factors
    intro b
    obtain ⟨⟨u,s⟩,rfl⟩ := sur b
    exact ⟨q (u,1),R s,central u,⟨s,rfl⟩,factor u s⟩
  have hn : ∀ᶠ s in 𝓝 (1 : S), R s ∈ D :=
    hwords.mono fun s h => map_words R s h
  have hsmall := smallTorus t q hfin D (fun b h => by
    obtain ⟨s,he⟩ := hbound h
    exact ⟨s,he⟩)
  have hvertical : ∀ᶠ b : D in 𝓝 (1 : D), (g.read (b : G)).1 = 0 := by
    have tv : Tendsto (fun b : D => (b : G)) (𝓝 1) (𝓝 1) :=
      continuous_subtype_val.tendsto _
    have tr : Tendsto (fun b : D => (g.read (b : G)).1) (𝓝 1) (𝓝 0) :=
      (continuous_fst.tendsto (0 : TorusSpace r × E)).comp (g.toZero.comp tv)
    filter_upwards [tr.eventually hsmall,tv.eventually g.pt_read] with b h h'
    apply h (c.pt (g.read (b : G)).2)
    rw [← hp (g.read (b : G)),h']
    exact b.property
  have hzero (v : E) : g.pt (0,v) = R (c.pt v) := by
    rw [hp]
    change q (t.pt 0,c.pt v) = q (1,c.pt v)
    rw [t.pt_zero]
  obtain ⟨d,hdp,hinc,hdi⟩ := verticalChart g c R D hzero hn hvertical
  obtain ⟨hdl,hdb⟩ := transfer c d R D.subtype
    (fun _ _ h => Subtype.ext h) (fun b => by
      obtain ⟨s,he⟩ := hbound b.property
      exact ⟨s,he.symm⟩) hdp hs
  have hslice : ∀ᶠ v in 𝓝 (0 : TorusSpace r × E),
      g.pt v ∈ D ↔ v ∈ g.derived := by
    have tf : Tendsto (fun v : TorusSpace r × E => v.1) (𝓝 0) (𝓝 0) :=
      continuous_fst.tendsto _
    have ts : Tendsto (fun v : TorusSpace r × E => c.pt v.2) (𝓝 0) (𝓝 1) :=
      c.toOne.comp (continuous_snd.tendsto (0 : TorusSpace r × E))
    filter_upwards [tf.eventually hsmall,ts.eventually hn] with v hl hr'
    rw [hp v,hv v]
    constructor
    · exact hl (c.pt v.2)
    · intro he
      rw [he,t.pt_zero]
      exact hr'
  let X : TorusSpace r × E → G := fun v => q (t.pt v.1,Y v.2)
  have hX : g.Exponential X := quotientExponential t c g q hcont hp hta Y hY
  have hmem (v : TorusSpace r × E) (h : v.1 = 0) : X v ∈ D := by
    change q (t.pt v.1,Y v.2) ∈ D
    rw [h,t.pt_zero]
    exact map_words R _ (exponential_mem hY (words S) hwords v.2)
  have heq : D = Subgroup.closure (X '' (g.derived : Set (TorusSpace r × E))) := by
    let H := Subgroup.closure (X '' (g.derived : Set (TorusSpace r × E)))
    apply le_antisymm
    · apply words_le_of_near_central_factors H
      filter_upwards [hX.covers univ univ_mem] with b h
      obtain ⟨v,_,rfl⟩ := h
      refine ⟨q (t.pt v.1,1),R (Y v.2),central _,?_,factor _ _⟩
      apply Subgroup.subset_closure
      refine ⟨(0,v.2),(hv _).mpr rfl,?_⟩
      change q (t.pt 0,Y v.2) = q (1,Y v.2)
      rw [t.pt_zero]
    · rw [Subgroup.closure_le]
      rintro _ ⟨v,hv',rfl⟩
      exact hmem v ((hv v).mp hv')
  refine ⟨t,g,d,X,hte,hp,hgl,hdl,hX,hb,hv,heq,words_connected G,?_,hslice,hinc,hdi,
    verticalEquivalence g d hv (fun x y => by rw [hb,hdb]),?_,I,hI,hsem,k,?_⟩
  · intro v
    rw [hv]
    constructor
    · intro h z
      apply hmem
      change z • v.1 = 0
      rw [h,smul_zero]
    · intro h
      have ht : Tendsto (fun z : ℂ => z • v.1) (𝓝 0) (𝓝 0) := by
        simpa only [zero_smul] using (ray v.1).continuousAt.tendsto
      have hz : (fun z : ℂ => z • v.1) =ᶠ[𝓝 0] fun _ => (0 : TorusSpace r) := by
        filter_upwards [ht.eventually hsmall] with z hz
        exact hz (Y (z • v.2)) (h z)
      exact (ray v.1).unique ((hasDerivAt_const (0 : ℂ) (0 : TorusSpace r)).congr_of_eventuallyEq hz)
  · intro x y
    rw [hdb]
    exact hi x y
  · intro x y
    rw [hdb]
    exact hk x y

end ComplexFiberBundle.Algebra.LieAlgebras

end
