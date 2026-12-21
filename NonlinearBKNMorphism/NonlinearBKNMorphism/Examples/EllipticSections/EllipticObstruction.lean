import NonlinearBKNMorphism.Examples.EllipticSections.PeriodMonodromy
import NonlinearBKNMorphism.Examples.EllipticSections.MatrixParameter

/-!
# Elliptic monodromy and faithful matrix presentations

The Zariski closure of the elliptic translation monodromy in Example 4.20
is a smooth projective cubic. All the matrix and inverse matrix coordinates
of a regular presentation of this cubic are constant. The same obstruction
holds for holomorphic presentations using the elliptic covering charts.

For a connected matrix group acting faithfully and holomorphically we
can dispense with any extension from the monodromy to its closure. Each
complex one-parameter subgroup acts by translations. Its linear lift to
the elliptic cover forces the matrix entries to be entire and periodic
with respect to a full lattice, hence constant.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open Filter Set
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open NonlinearHodge.PaperGeometry

namespace NonlinearBKNMorphism.Examples.EllipticSections.Monodromy
open Subexamples.Conic.Elliptic Weierstrass

variable {L M : PeriodPair} {G : ReductiveGroup}

/-- Matrix and inverse matrix coefficients are the ambient coordinates
of the first paper's algebraic presentation. -/
def RegularPresentation (F : Curve M → G.Points) : Prop :=
  ∀ i, Regular (fun p ↦ G.coord (F p) i)

def HolomorphicPresentation (F : Base M → G.Points) : Prop :=
  ∀ i, MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (fun p ↦ G.coord (F p) i)

private theorem coord_inj (G : ReductiveGroup) : Function.Injective G.coord :=
  fun _ _ he => Subtype.ext ((linearUnitCoordinates G.n).injective he)

theorem RegularPresentation.constant {F : Curve M → G.Points}
    (hf : RegularPresentation F) (p q : Curve M) : F p = F q :=
  coord_inj G (funext fun i => (hf i).constant p q)

theorem projection_hol (M : PeriodPair) :
    MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (projection M) := by
  intro z
  obtain ⟨w,hw⟩ := translation M ((covering M).surjective (projection M z)).choose z
    (mem_chart_source _ (projection M z))
  rw [mdifferentiableAt_iff]
  exact ⟨(covering M).continuous.continuousAt, ((differentiableAt_id.add_const w).congr_of_eventuallyEq
    hw).differentiableWithinAt⟩

theorem HolomorphicPresentation.constant {F : Base M → G.Points}
    (hf : HolomorphicPresentation F) (p q : Base M) : F p = F q := by
  apply coord_inj G
  funext i
  let g := fun t : ℂ ↦ G.coord (F (projection M t)) i
  have hd : Differentiable ℂ g := fun t =>
    mdifferentiableAt_iff_differentiableAt.mp (((hf i) _).comp t (projection_hol M t))
  have hper (s t : ℂ) (ht : t ∈ M.lattice) : g (s+t) = g s := by
    have hz : projection M t = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ht
    simp only [g,map_add,hz,add_zero]
  obtain ⟨s,rfl⟩ := (covering M).surjective p
  obtain ⟨t,rfl⟩ := (covering M).surjective q
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic M.lattice g hd.continuous hper).isBounded s t

private theorem infinite_ne_zero {a : Base M} (ha : ¬ IsOfFinAddOrder a) : a ≠ 0 := by
  rintro rfl
  exact ha (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,by decide,by simp⟩)

/-- The obstruction on the closure of the actual fundamental-group image
in every faithful affine presentation of a reductive group. -/
theorem no_elliptic_presentation (L : PeriodPair) {a : Base M}
    (ha : ¬ IsOfFinAddOrder a) (s : ℂ) :
    projectiveClosure (range (model M ∘ displacement L (x := projection L s) a)) =
      {p | Vanishes (equation M) p} ∧
    (∀ (G : ReductiveGroup) (F : Curve M → G.Points),
      RegularPresentation F → ¬ Function.Injective F) ∧
    (∀ (G : ReductiveGroup) (F : Base M → G.Points),
      HolomorphicPresentation F → ¬ Function.Injective F) := by
  refine ⟨(elliptic_closure L M a ha s).1,?_,?_⟩
  · intro G F hf hi
    exact infinite_ne_zero ha ((uniformization M).injective
      (hi (hf.constant (uniformization M a) (uniformization M 0))))
  · intro G F hf hi
    exact infinite_ne_zero ha (hi (hf.constant a 0))

/-- An extension of a lift to the translation closure would identify
the two distinct generators of the period action. -/
theorem obstruction_of_constant (L : PeriodPair) {a : Base M}
    (ha : ¬ IsOfFinAddOrder a) (s : ℂ)
    (ρ : FundamentalGroup (Base L) (projection L s) →* G.Points)
    (act : G.Points → Base M → Base M)
    (hact : ∀ γ y, act (ρ γ) y = y + displacement L a γ)
    (hρ : ∀ γ δ, ρ γ = ρ δ) : False := by
  let γ : FundamentalGroup (Base L) (projection L s) := .of (.mk (loop L s (1,0)))
  let δ : FundamentalGroup (Base L) (projection L s) := .of (.mk (loop L s (0,1)))
  have he := (hact γ 0).symm.trans ((congrArg (fun g => act g 0) (hρ γ δ)).trans (hact δ 0))
  rw [zero_add,zero_add] at he
  exact infinite_ne_zero ha ((generators L s a).1.symm.trans (he.trans (generators L s a).2))

theorem obstruction_of_regular_extension (L : PeriodPair) {a : Base M}
    (ha : ¬ IsOfFinAddOrder a) (s : ℂ)
    (ρ : FundamentalGroup (Base L) (projection L s) →* G.Points)
    (act : G.Points → Base M → Base M)
    (hact : ∀ γ y, act (ρ γ) y = y + displacement L a γ)
    (F : Curve M → G.Points) (hf : RegularPresentation F)
    (he : ∀ γ, F (uniformization M (displacement L a γ)) = ρ γ) : False :=
  obstruction_of_constant L ha s ρ act hact (fun γ δ =>
    (he γ).symm.trans ((hf.constant _ _).trans (he δ)))

theorem obstruction_of_holomorphic_extension (L : PeriodPair) {a : Base M}
    (ha : ¬ IsOfFinAddOrder a) (s : ℂ)
    (ρ : FundamentalGroup (Base L) (projection L s) →* G.Points)
    (act : G.Points → Base M → Base M)
    (hact : ∀ γ y, act (ρ γ) y = y + displacement L a γ)
    (F : Base M → G.Points) (hf : HolomorphicPresentation F)
    (he : ∀ γ, F (displacement L a γ) = ρ γ) : False :=
  obstruction_of_constant L ha s ρ act hact (fun γ δ =>
    (he γ).symm.trans ((hf.constant _ _).trans (he δ)))

end NonlinearBKNMorphism.Examples.EllipticSections.Monodromy

namespace NonlinearBKNMorphism.Examples.EllipticSections.Monodromy
open Subexamples.Conic.Elliptic

variable {M : PeriodPair} {G : ReductiveGroup}

local notation "J" => 𝓘(ℂ,ℂ)

private theorem differentiable_lift {u : ℂ → ℂ} {p : ℂ → Base M}
    (hu : Continuous u) (hp : MDifferentiable J J p) (he : projection M ∘ u = p) :
    Differentiable ℂ u := by
  intro t
  let c := atlasChart M (u t)
  have hc : p t ∈ c.source := by
    rw [← he]
    exact ((covering M).isLocalHomeomorph (projection M) (group M)).apply_self_mem_localInverseAt_source
  have hd : MDifferentiableAt J J c (p t) := by
    have hmem : c ∈ atlas ℂ (Base M) := mem_range_self _
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (I := J) (n := ∞) hmem) hc).mdifferentiableAt (by simp)
  apply (mdifferentiableAt_iff_differentiableAt.mp (hd.comp t (hp t))).congr_of_eventuallyEq
  have ht : u t ∈ c.target :=
    ((covering M).isLocalHomeomorph (projection M) (group M)).self_mem_localInverseAt_target
  filter_upwards [hu.continuousAt.eventually (c.open_target.eventually_mem ht)] with z hz
  rw [← he]
  have h := c.right_inv hz
  rw [show ⇑c.symm = _ from atlasChart_symm M (u t)] at h
  exact h.symm

/-- A holomorphic family of automorphisms through the identity acts by
translations. Lifting the family makes the lattice increments constant. -/
theorem elliptic_family (T : ℂ → Base M → Base M)
    (h₀ : ∀ y, T 0 y = y)
    (hc : Continuous (fun v : ℂ × ℂ => T v.1 (projection M v.2)))
    (hh : ∀ z, MDifferentiable J J (fun w : ℂ => T z (projection M w))) :
    ∀ z y, T z y = y + T z 0 := by
  let c := (covering M).isCoveringMap (projection M) (group M)
  let h : C(ℂ × ℂ,Base M) := ⟨_,hc⟩
  have hbase : projection M 0 = h (0,0) := (h₀ _).symm
  obtain ⟨u,⟨hu,he⟩,_⟩ := c.existsUnique_continuousMap_lifts h (0,0) 0 hbase
  have hv (z w : ℂ) : projection M (u (z,w)) = T z (projection M w) := congrFun he (z,w)
  have h0 : (fun w => u (0,w)) = id := by
    apply c.eq_of_comp_eq (u.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_id _ 0 hu
    exact funext fun w => (hv 0 w).trans (h₀ _)
  intro z y
  let g := fun w => u (z,w) - w
  have hd : Differentiable ℂ g := (differentiable_lift
    (u.continuous.comp (continuous_const.prodMk continuous_id)) (hh z) (funext (hv z))).sub
      differentiable_id
  have hper (s t : ℂ) (ht : t ∈ M.lattice) : g (s+t) = g s := by
    have hz : projection M t = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ht
    have heq : (fun r => u (r,s+t)) = (fun r => u (r,s) + t) := by
      apply c.eq_of_comp_eq
        (u.continuous.comp (continuous_id.prodMk continuous_const))
        ((u.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const) _ 0
      · change u (0,s+t) = u (0,s) + t
        rw [show u (0,s+t) = s+t from congrFun h0 _,show u (0,s) = s from congrFun h0 _]
      · funext r
        change projection M (u (r,s+t)) = projection M (u (r,s) + t)
        rw [hv,map_add,hz,add_zero,map_add,hv,hz,add_zero]
    unfold g
    rw [show u (z,s+t) = u (z,s) + t from congrFun heq z]
    abel
  obtain ⟨w,rfl⟩ := (covering M).surjective y
  have heq := hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic M.lattice g hd.continuous hper).isBounded w 0
  change u (z,w) - w = u (z,0) - 0 at heq
  rw [sub_zero] at heq
  have hact := congrArg (projection M) (sub_eq_iff_eq_add.mp heq)
  rw [map_add,hv,hv,map_zero,add_comm] at hact
  exact hact

/-- Holomorphic homomorphisms from the additive line to the elliptic
curve are linear maps followed by the quotient. -/
theorem linear_orbit (b : ℂ → Base M) (hb : MDifferentiable J J b)
    (h0 : b 0 = 0) (hadd : ∀ z w, b (z+w) = b z + b w) :
    ∃ d : ℂ, ∀ z, b z = projection M (z * d) := by
  let c := (covering M).isCoveringMap (projection M) (group M)
  obtain ⟨u,⟨hzero,he⟩,_⟩ := c.existsUnique_continuousMap_lifts ⟨b,hb.continuous⟩ 0 0
    ((map_zero _).trans h0.symm)
  have hu := differentiable_lift u.continuous hb he
  have heq (z : ℂ) : projection M (u z) = b z := congrFun he z
  have add (w : ℂ) : (fun z => u (z+w)) = (fun z => u z + u w) := by
    apply c.eq_of_comp_eq (u.continuous.comp (continuous_id.add continuous_const))
      (u.continuous.add continuous_const) _ 0
    · change u (0+w) = u 0 + u w
      rw [hzero,zero_add,zero_add]
    · funext z
      change projection M (u (z+w)) = projection M (u z + u w)
      rw [map_add (projection M),heq,heq,heq,hadd]
  let d := deriv u 0
  have hd (w : ℂ) : HasDerivAt u d w := by
    have h := (hu 0).hasDerivAt.add_const (u w)
    rw [← add w] at h
    have h' := (hu (0+w)).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).add_const w)
    have hu' : deriv u (0+w) * 1 = d := h'.unique h
    rw [zero_add,mul_one] at hu'
    rw [← hu']
    exact (hu w).hasDerivAt
  let F := fun z : ℂ => u z - z * d
  have hD (w : ℂ) : HasDerivAt F 0 w := by
    have h := (hd w).sub ((hasDerivAt_id' w).mul_const d)
    simpa only [one_mul,sub_self] using! h
  refine ⟨d,fun z => ?_⟩
  have hz := is_const_of_deriv_eq_zero (fun w => (hD w).differentiableAt)
    (fun w => (hD w).deriv) z 0
  simp only [F,hzero,zero_mul,sub_zero,sub_eq_zero] at hz
  exact (heq z).symm.trans (congrArg (projection M) hz)

universe u
variable {Y : ComplexManifold.{u}} (A : G.Points →* CategoryTheory.Aut Y)
    (e : Base M ≃ Y.carrier)

def transport (g : G.Points) (y : Base M) : Base M :=
  e.symm (evalAut Y (A g) (e y))

theorem transport_one (y : Base M) : transport A e 1 y = y := by
  rw [transport,map_one]
  exact e.symm_apply_apply _

theorem transport_mul (g h : G.Points) (y : Base M) :
    transport A e (g*h) y = transport A e g (transport A e h y) := by
  simp only [transport,map_mul,e.apply_symm_apply]
  rfl

theorem transport_inj (hi : Function.Injective A) {g h : G.Points}
    (hh : ∀ y, transport A e g y = transport A e h y) : g = h := by
  apply hi
  apply CategoryTheory.Aut.ext
  apply CategoryTheory.Iso.ext
  apply ComplexManifold.HolomorphicMap.ext
  intro y
  obtain ⟨y,rfl⟩ := e.surjective y
  exact e.symm.injective (hh y)

variable (he : MDifferentiable J 𝓘(ℂ,Y.model) e)
    (he' : MDifferentiable 𝓘(ℂ,Y.model) J e.symm)
    (hA : HolomorphicAction G Y A)

include he he' hA in
private theorem transport_hol {f : ℂ → G.Points}
    (hf : Differentiable ℂ (G.coord ∘ f)) :
    MDifferentiable 𝓘(ℂ,ℂ × ℂ) J
      (fun v : ℂ × ℂ => transport A e (f v.1) (projection M v.2)) := by
  let g := fun u : Fin 2 → ℂ => f (u 0)
  let p := fun u : Fin 2 → ℂ => e (projection M (u 1))
  have hg : Differentiable ℂ (G.coord ∘ g) := hf.comp (differentiable_apply 0)
  have hp : MDifferentiable 𝓘(ℂ,Fin 2 → ℂ) 𝓘(ℂ,Y.model) p := by
    intro u
    exact ((he _).comp _ (projection_hol M _)).comp u
      (mdifferentiableAt_iff_differentiableAt.mpr (differentiable_apply 1 u))
  have ht := hA 2 univ isOpen_univ g p hg.differentiableOn hp.mdifferentiableOn
  let q : ℂ × ℂ → Fin 2 → ℂ := fun v => ![v.1,v.2]
  have hq : Differentiable ℂ q := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i
    · exact differentiable_fst
    · exact differentiable_snd
  intro v
  exact (he' _).comp v ((ht.mdifferentiableAt (x := q v) univ_mem).comp v
    (mdifferentiableAt_iff_differentiableAt.mpr (hq v)))

include he he' hA in
/-- A holomorphic one-parameter subgroup acts by a linear shift of the
coordinate on the universal cover, for any identification of the given
manifold with the elliptic curve. -/
theorem action_linear {f : ℂ → G.Points} (h0 : f 0 = 1)
    (hm : ∀ z w, f (z+w) = f z * f w) (hf : Differentiable ℂ (G.coord ∘ f)) :
    ∃ d : ℂ, ∀ z y, transport A e (f z) y = y + projection M (z * d) := by
  let T := fun z => transport A e (f z)
  have ht := transport_hol A e he he' hA hf
  have ht₀ : ∀ y, T 0 y = y := by
    intro y
    change transport A e (f 0) y = y
    rw [h0,transport_one]
  have ht' (z : ℂ) : MDifferentiable J J (fun w : ℂ => T z (projection M w)) := by
    intro w
    have h : DifferentiableAt ℂ (fun w : ℂ => (z,w)) w :=
      (differentiableAt_const z).prodMk differentiableAt_id
    exact (ht (z,w)).comp w (mdifferentiableAt_iff_differentiableAt.mpr h)
  have htrans := elliptic_family T ht₀ ht.continuous ht'
  let b := fun z => T z 0
  have hb : MDifferentiable J J b := by
    have eq : b = fun z => T z (projection M 0) := by rw [map_zero]
    rw [eq]
    intro z
    have h : DifferentiableAt ℂ (fun z : ℂ => (z,(0 : ℂ))) z :=
      differentiableAt_id.prodMk (differentiableAt_const (0:ℂ))
    have hcomp := (ht (z,0)).comp z (mdifferentiableAt_iff_differentiableAt.mpr h)
    exact hcomp
  have hsum (z w : ℂ) : b (z+w) = b z + b w := by
    change transport A e (f (z+w)) 0 = _
    rw [hm,transport_mul]
    exact (htrans z (b w)).trans (add_comm _ _)
  obtain ⟨d,hd⟩ := linear_orbit b hb (ht₀ 0) hsum
  exact ⟨d,fun z y => (htrans z y).trans (congrArg (y + ·) (hd z))⟩

include he he' hA in
/-- A connected complex linear algebraic group acting faithfully and
holomorphically on an elliptic curve is trivial. Neither the existence of
a Kähler metric nor a regular extension of the monodromy is used. -/
theorem elliptic_action_trivial (hi : Function.Injective A)
    (hc : IsConnected (range G.coord)) (g : G.Points) : g = 1 := by
  by_contra hg
  obtain ⟨f,h0,hm,hf,z,hz⟩ := G.exists_complex_parameter hc ⟨g,hg⟩
  obtain ⟨d,hd⟩ := action_linear A e he he' hA h0 hm hf
  apply hz
  by_cases h : d = 0
  · apply transport_inj A e hi
    intro y
    rw [hd,h,mul_zero,map_zero,add_zero,transport_one]
  apply coord_inj G
  funext i
  let k := fun t : ℂ => G.coord (f (t/d)) i
  have hdiff : Differentiable ℂ k := (differentiable_pi.mp hf i).comp
    (differentiable_id.div_const d)
  have hper (s t : ℂ) (ht : t ∈ M.lattice) : k (s+t) = k s := by
    have hzero : projection M t = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ht
    have ht' : f ((s+t)/d) = f (s/d) := by
      apply transport_inj A e hi
      intro y
      rw [hd,hd,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h,map_add,hzero,add_zero]
    exact congrArg (fun g => G.coord g i) ht'
  have heq := hdiff.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic M.lattice k hdiff.continuous hper).isBounded
    (z*d) 0
  simpa only [k,mul_div_cancel_right₀ _ h,zero_div,h0] using heq

include he he' hA in
/-- The monodromy on the actual fundamental group cannot be obtained by
any lift to a connected faithful holomorphic matrix presentation. -/
theorem no_elliptic_lift (hi : Function.Injective A) (hc : IsConnected (range G.coord))
    (L : PeriodPair) {a : Base M} (ha : ¬ IsOfFinAddOrder a) (s : ℂ)
    (ρ : FundamentalGroup (Base L) (projection L s) →* G.Points)
    (hρ : ∀ γ y, transport A e (ρ γ) y = y + displacement L a γ) : False :=
  obstruction_of_constant L ha s ρ (transport A e) hρ (fun γ δ =>
    (elliptic_action_trivial A e he he' hA hi hc (ρ γ)).trans
      (elliptic_action_trivial A e he he' hA hi hc (ρ δ)).symm)

/-- Direct obstruction to a presentation by a Definition 5.20 object,
even after changing fiber coordinates by an arbitrary biholomorphism. -/
theorem no_definition520_lift {K : KahlerBase.{u}} (X : ReductiveOfKahlerType K)
    (e : Base M ≃ X.Y.carrier) (he : MDifferentiable J 𝓘(ℂ,X.Y.model) e)
    (he' : MDifferentiable 𝓘(ℂ,X.Y.model) J e.symm)
    (L : PeriodPair) {a : Base M} (ha : ¬ IsOfFinAddOrder a) (s : ℂ)
    (φ : FundamentalGroup (Base L) (projection L s) →* K.PiOne)
    (hρ : ∀ γ y, X.act (X.ρ (φ γ)) (e y) = e (y + displacement L a γ)) : False := by
  apply no_elliptic_lift X.action e he he' X.holomorphic X.faithful X.connected L ha s
    (X.ρ.comp φ)
  intro γ y
  exact (congrArg e.symm (hρ γ y)).trans (e.symm_apply_apply _)

end NonlinearBKNMorphism.Examples.EllipticSections.Monodromy
