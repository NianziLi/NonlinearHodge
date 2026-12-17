import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteOrbitDifferentialTest
import ComplexFiberBundle.Geometry.AssociatedBundles.HolomorphicActionQuotientAtlas
import Mathlib.Tactic.Abel

/-
Li–Sheng, arXiv:2602.13838v3, Holomorphic connections, Corollary 3.2,
line 1106. This is the product-chart argument for effective reduction.
We present a holomorphic principal bundle by its equivariant product atlas
and holomorphic transition functions. The section in chart i is frame i s 1.
The total spaces below carry the orbit quotient topologies. Holomorphy
of bundle maps is checked on all overlaps in centered complex coordinates.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace NzLean.HolomorphicConnections
namespace ReductionCharts

structure Domains (S ι : Type*) [TopologicalSpace S] where
  dom : ι → Set S
  opens : ∀ i, IsOpen (dom i)
  covers : ∀ s, ∃ i, s ∈ dom i

/-- Product charts written in the direction from the product to the bundle.
The functions outside the indicated open sets have no geometric significance. -/
structure ProductAtlas {S ι : Type*} [TopologicalSpace S] (U : Domains S ι)
    (F X : Type*) [TopologicalSpace F] [TopologicalSpace X] where
  proj : X → S
  fiber : ι → X → F
  frame : ι → S → F → X
  cont_proj : Continuous proj
  proj_frame : ∀ i s, s ∈ U.dom i → ∀ a, proj (frame i s a) = s
  fiber_frame : ∀ i s, s ∈ U.dom i → ∀ a, fiber i (frame i s a) = a
  frame_fiber : ∀ i x, proj x ∈ U.dom i → frame i (proj x) (fiber i x) = x
  cont_fiber : ∀ i x, proj x ∈ U.dom i → ContinuousAt (fiber i) x
  cont_frame : ∀ i s, s ∈ U.dom i → ∀ a,
    ContinuousAt (fun z : S × F => frame i z.1 z.2) (s,a)

structure Principal {S ι : Type*} [TopologicalSpace S] (U : Domains S ι)
    (G P : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace P]
    extends ProductAtlas U G P where
  right : P → G → P
  right_one : ∀ p, right p 1 = p
  right_mul : ∀ p g h, right (right p g) h = right p (g * h)
  over_right : ∀ p g, proj (right p g) = proj p
  equivariant : ∀ i s, s ∈ U.dom i → ∀ g h,
    right (frame i s g) h = frame i s (g * h)
  transition : ι → ι → S → G
  section_rule : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j →
    frame j s 1 = right (frame i s 1) (transition i j s)

section Descent

variable {X W Z : Type*} [TopologicalSpace X] [TopologicalSpace W]
  [TopologicalSpace Z]

theorem mkContinuous (r : Setoid X) : Continuous (Quotient.mk r) := by
  rw [continuous_def]
  intro s hs
  exact hs

theorem liftContinuous {r : Setoid X} {v : Quotient r → Z}
    (h : Continuous (fun x => v (Quotient.mk r x))) : Continuous v := by
  rw [continuous_def]
  intro s hs
  exact hs.preimage h

/-- The quotient topology tests continuity on an open saturated region. -/
theorem descendAt {f : X → W} {u : X → Z} {v : W → Z} {O : Set W}
    (test : ∀ T : Set W, IsOpen (f ⁻¹' T) → IsOpen T)
    (hO : IsOpen (f ⁻¹' O))
    (hc : ∀ x, f x ∈ O → ContinuousAt u x)
    (comm : ∀ x, f x ∈ O → v (f x) = u x)
    (y : W) (hy : y ∈ O) : ContinuousAt v y := by
  change Tendsto v (𝓝 y) (𝓝 (v y))
  apply tendsto_def.mpr
  intro T hT
  obtain ⟨V,hVT,hV,hyV⟩ := mem_nhds_iff.mp hT
  have e : f ⁻¹' (O ∩ v ⁻¹' V) = f ⁻¹' O ∩ u ⁻¹' V := by
    apply Set.ext
    intro x
    change (f x ∈ O ∧ v (f x) ∈ V) ↔ (f x ∈ O ∧ u x ∈ V)
    constructor
    · rintro ⟨hx,h⟩
      rw [comm x hx] at h
      exact ⟨hx,h⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx,by rw [comm x hx]; exact h⟩
  have hop : IsOpen (O ∩ v ⁻¹' V) := by
    apply test
    rw [e,isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem (hO.mem_nhds hx.1) (hc x hx.1 (hV.mem_nhds hx.2))
  exact mem_of_superset (hop.mem_nhds ⟨hy,hyV⟩) (fun _ hx => hVT hx.2)

/-- The open surjection id × q detects open subsets of the product.
A rectangle about a lift gives a rectangle about its image by openness of q. -/
theorem openFromProd {S G Q : Type*} [TopologicalSpace S]
    [TopologicalSpace G] [TopologicalSpace Q] {q : G → Q}
    (ho : IsOpenMap q) (hs : Function.Surjective q)
    (T : Set (S × Q))
    (hT : IsOpen (Prod.map (id : S → S) q ⁻¹' T)) : IsOpen T := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨s,a⟩ ha
  obtain ⟨g,rfl⟩ := hs a
  have hx : (s,g) ∈ Prod.map (id : S → S) q ⁻¹' T := ha
  have hm := hT.mem_nhds hx
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hm ⊢
  obtain ⟨u,hu,v,hv,hsub⟩ := hm
  obtain ⟨w,hw,hwopen,hgw⟩ := mem_nhds_iff.mp hv
  have hqw : q '' w ∈ 𝓝 (q g) :=
    (ho w hwopen).mem_nhds ⟨g,hgw,rfl⟩
  refine ⟨u,hu,q '' w,hqw,?_⟩
  rintro ⟨t,b⟩ htb
  change t ∈ u ∧ b ∈ q '' w at htb
  obtain ⟨ht,k,hk,rfl⟩ := htb
  exact hsub (show (t,k) ∈ Set.prod u v from ⟨ht,hw hk⟩)

end Descent

section Atlas

variable {S ι F X Z : Type*} [TopologicalSpace S] [TopologicalSpace F]
  [TopologicalSpace X] [TopologicalSpace Z] {U : Domains S ι}

/-- Each chart is a homeomorphism of the actual open subspaces. -/
def ProductAtlas.trivialization (C : ProductAtlas U F X) (i : ι) :
    ({s : S // s ∈ U.dom i} × F) ≃ₜ {x : X // C.proj x ∈ U.dom i} where
  toFun z := ⟨C.frame i z.1.1 z.2,by
    rw [C.proj_frame i z.1.1 z.1.2]
    exact z.1.2⟩
  invFun x := (⟨C.proj x.1,x.2⟩,C.fiber i x.1)
  left_inv := by
    intro z
    apply Prod.ext
    · exact Subtype.ext (C.proj_frame i z.1.1 z.1.2 z.2)
    · exact C.fiber_frame i z.1.1 z.1.2 z.2
  right_inv := by
    intro x
    exact Subtype.ext (C.frame_fiber i x.1 x.2)
  continuous_toFun := by
    have a : Continuous (fun z : {s : S // s ∈ U.dom i} × F => (z.1.1,z.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have b : Continuous (fun z : {s : S // s ∈ U.dom i} × F =>
        C.frame i z.1.1 z.2) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact Filter.Tendsto.comp (C.cont_frame i z.1.1 z.1.2 z.2) (a.tendsto z)
    exact b.subtype_mk (fun z => by
      rw [C.proj_frame i z.1.1 z.1.2]
      exact z.1.2)
  continuous_invFun := by
    have a : Continuous (fun x : {x : X // C.proj x ∈ U.dom i} => C.proj x.1) :=
      C.cont_proj.comp continuous_subtype_val
    have b : Continuous (fun x : {x : X // C.proj x ∈ U.dom i} => C.fiber i x.1) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hv : ContinuousAt (fun z : {z : X // C.proj z ∈ U.dom i} => z.1) x :=
        continuous_subtype_val.continuousAt
      exact Filter.Tendsto.comp (C.cont_fiber i x.1 x.2) hv
    have c : Continuous (fun x : {x : X // C.proj x ∈ U.dom i} =>
        (⟨C.proj x.1,x.2⟩ : {s : S // s ∈ U.dom i})) :=
      a.subtype_mk (fun x => x.2)
    exact c.prodMk b

def Matches (C : ProductAtlas U F X) (H : ProductAtlas U F Z) (f : X → Z) : Prop :=
  ∀ i s, s ∈ U.dom i → ∀ y, f (C.frame i s y) = H.frame i s y

variable {C : ProductAtlas U F X} {H : ProductAtlas U F Z} {f : X → Z}

theorem Matches.in_frame (h : Matches C H f) (i : ι) (x : X)
    (hx : C.proj x ∈ U.dom i) :
    f x = H.frame i (C.proj x) (C.fiber i x) :=
  (congrArg f (C.frame_fiber i x hx)).symm.trans (h i (C.proj x) hx (C.fiber i x))

theorem Matches.over (h : Matches C H f) (x : X) : H.proj (f x) = C.proj x := by
  obtain ⟨i,hi⟩ := U.covers (C.proj x)
  rw [h.in_frame i x hi,H.proj_frame i (C.proj x) hi]

theorem Matches.continuous (h : Matches C H f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := U.covers (C.proj x)
  refine descendAt (f := id) (O := C.proj ⁻¹' U.dom i)
    (u := fun z => H.frame i (C.proj z) (C.fiber i z)) (v := f)
    (fun _ a => a) ((U.opens i).preimage C.cont_proj) ?_
    (fun z hz => h.in_frame i z hz) x hi
  intro z hz
  exact Filter.Tendsto.comp (H.cont_frame i (C.proj z) hz (C.fiber i z))
    (C.cont_proj.continuousAt.prodMk (C.cont_fiber i z hz))

/-- The inverse obtained from local identity maps is independent of the
choice of a chart, as witnessed by the two inverse identities. -/
theorem Matches.homeomorph (h : Matches C H f) :
    ∃ e : X ≃ₜ Z, (∀ x, e x = f x) ∧ Matches C H e ∧ Matches H C e.symm := by
  let pick : S → ι := fun s => Classical.choose (U.covers s)
  have ok (s : S) : s ∈ U.dom (pick s) := Classical.choose_spec (U.covers s)
  let k : Z → X := fun z =>
    C.frame (pick (H.proj z)) (H.proj z) (H.fiber (pick (H.proj z)) z)
  have kl : Function.LeftInverse k f := by
    intro x
    let i := pick (C.proj x)
    have hi : C.proj x ∈ U.dom i := ok _
    have hv : H.fiber i (f x) = C.fiber i x := by
      rw [h.in_frame i x hi,H.fiber_frame i (C.proj x) hi]
    change C.frame (pick (H.proj (f x))) (H.proj (f x))
      (H.fiber (pick (H.proj (f x))) (f x)) = x
    rw [h.over x]
    change C.frame i (C.proj x) (H.fiber i (f x)) = x
    rw [hv,C.frame_fiber i x hi]
  have kr : Function.RightInverse k f := by
    intro z
    let i := pick (H.proj z)
    have hi : H.proj z ∈ U.dom i := ok _
    exact (h i (H.proj z) hi (H.fiber i z)).trans (H.frame_fiber i z hi)
  have hk : Matches H C k := by
    intro i s hs y
    rw [← h i s hs y]
    exact kl _
  let e : X ≃ₜ Z := {
    toEquiv := ⟨f,k,kl,kr⟩
    continuous_toFun := h.continuous
    continuous_invFun := hk.continuous
  }
  exact ⟨e,fun _ => rfl,h,hk⟩

end Atlas

section PrincipalFacts

variable {S ι G P : Type*} [TopologicalSpace S] {U : Domains S ι}
  [Group G] [TopologicalSpace G] [TopologicalSpace P] (D : Principal U G P)

theorem Principal.right_formula (i : ι) (p : P) (hp : D.proj p ∈ U.dom i) (g : G) :
    D.right p g = D.frame i (D.proj p) (D.fiber i p * g) := by
  have e := congrArg (fun z => D.right z g) (D.frame_fiber i p hp)
  exact e.symm.trans (D.equivariant i (D.proj p) hp (D.fiber i p) g)

theorem Principal.fiber_right (i : ι) (p : P) (hp : D.proj p ∈ U.dom i) (g : G) :
    D.fiber i (D.right p g) = D.fiber i p * g := by
  rw [D.right_formula i p hp g,D.fiber_frame i (D.proj p) hp]

theorem Principal.fiber_change (i j : ι) (s : S) (hi : s ∈ U.dom i)
    (hj : s ∈ U.dom j) (a : G) :
    D.fiber i (D.frame j s a) = D.transition i j s * a := by
  have e : D.frame j s a = D.frame i s (D.transition i j s * a) := by
    calc
      D.frame j s a = D.right (D.frame j s 1) a := by
        rw [D.equivariant j s hj,one_mul]
      _ = D.frame i s (D.transition i j s * a) := by
        rw [D.section_rule i j s hi hj,D.right_mul,D.equivariant i s hi,one_mul]
  rw [e,D.fiber_frame i s hi]

theorem Principal.torsor (p r : P) (he : D.proj r = D.proj p) :
    ∃! g : G, D.right p g = r := by
  obtain ⟨i,hi⟩ := U.covers (D.proj p)
  have hj : D.proj r ∈ U.dom i := by rw [he]; exact hi
  refine ⟨(D.fiber i p)⁻¹ * D.fiber i r,?_,?_⟩
  · change D.right p ((D.fiber i p)⁻¹ * D.fiber i r) = r
    rw [D.right_formula i p hi,← mul_assoc,mul_inv_cancel,one_mul]
    have h := D.frame_fiber i r hj
    rw [he] at h
    exact h
  · intro g hg
    change D.right p g = r at hg
    have h := D.fiber_right i p hi g
    rw [hg] at h
    rw [h,← mul_assoc,inv_mul_cancel,one_mul]

theorem Principal.cont_right (hm : Continuous (fun z : G × G => z.1 * z.2)) :
    Continuous (fun z : P × G => D.right z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨i,hi⟩ := U.covers (D.proj z.1)
  have hp : Continuous (fun x : P × G => D.proj x.1) :=
    D.cont_proj.comp continuous_fst
  refine descendAt (f := id) (O := {x : P × G | D.proj x.1 ∈ U.dom i})
    (u := fun x : P × G => D.frame i (D.proj x.1) (D.fiber i x.1 * x.2))
    (v := fun x : P × G => D.right x.1 x.2)
    (fun _ h => h) ((U.opens i).preimage hp) ?_
    (fun x hx => D.right_formula i x.1 hx x.2) z hi
  intro x hx
  have c₁ : ContinuousAt (Prod.fst : P × G → P) x := continuous_fst.continuousAt
  have c : ContinuousAt (fun w : P × G => D.fiber i w.1) x :=
    Filter.Tendsto.comp (D.cont_fiber i x.1 hx) c₁
  have m : ContinuousAt (fun w : P × G => D.fiber i w.1 * w.2) x :=
    (hm.tendsto (D.fiber i x.1,x.2)).comp (c.prodMk continuous_snd.continuousAt)
  exact Filter.Tendsto.comp
    (D.cont_frame i (D.proj x.1) hx (D.fiber i x.1 * x.2))
    (hp.continuousAt.prodMk m)

end PrincipalFacts

section KernelQuotient

variable {S ι G P Q : Type*} [TopologicalSpace S] {U : Domains S ι}
  [Group G] [TopologicalSpace G] [TopologicalSpace P] [Group Q]
  (D : Principal U G P) (q : G →* Q)

/-- Right orbits of the kernel of the specified group quotient. -/
def kernelOrbit : Setoid P where
  r p r := ∃ g : G, q g = 1 ∧ D.right p g = r
  iseqv := {
    refl := fun p => ⟨1,map_one q,D.right_one p⟩
    symm := by
      rintro p r ⟨g,hg,hr⟩
      refine ⟨g⁻¹,?_,?_⟩
      · rw [map_inv,hg,inv_one]
      · rw [← hr,D.right_mul,mul_inv_cancel,D.right_one]
    trans := by
      rintro p r t ⟨g,hg,hr⟩ ⟨k,hk,ht⟩
      refine ⟨g * k,?_,?_⟩
      · rw [map_mul,hg,hk,one_mul]
      · rw [← D.right_mul,hr,ht]
  }

abbrev Reduced := Quotient (kernelOrbit D q)

def coset (p : P) : Reduced D q := Quotient.mk (kernelOrbit D q) p

theorem coset_eq (p r : P) :
    coset D q p = coset D q r ↔ ∃ g : G, q g = 1 ∧ D.right p g = r :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem coset_surjective : Function.Surjective (coset D q) :=
  fun z => ⟨Quotient.out z,Quotient.out_eq z⟩

def quotientProj : Reduced D q → S :=
  Quotient.lift D.proj (by
    intro p r h
    change ∃ g : G, q g = 1 ∧ D.right p g = r at h
    obtain ⟨g,_,e⟩ := h
    exact (D.over_right p g).symm.trans (congrArg D.proj e))

def quotientFiber (i : ι) (z : Reduced D q) : Q :=
  q (D.fiber i (Quotient.out z))

theorem quotientFiber_mk (i : ι) (p : P) (hp : D.proj p ∈ U.dom i) :
    quotientFiber D q i (coset D q p) = q (D.fiber i p) := by
  let z := coset D q p
  have e : coset D q p = coset D q (Quotient.out z) := (Quotient.out_eq z).symm
  obtain ⟨n,hn,he⟩ := (coset_eq D q p (Quotient.out z)).mp e
  change q (D.fiber i (Quotient.out z)) = q (D.fiber i p)
  rw [← he,D.fiber_right i p hp,map_mul,hn,mul_one]

def quotientRight (sur : Function.Surjective q) (z : Reduced D q) (a : Q) :
    Reduced D q :=
  coset D q (D.right (Quotient.out z) (Classical.choose (sur a)))

/-- Both choices of representatives disappear in the quotient. -/
theorem quotientRight_mk (sur : Function.Surjective q) (p : P) (g : G) :
    quotientRight D q sur (coset D q p) (q g) = coset D q (D.right p g) := by
  let z := coset D q p
  let k := Classical.choose (sur (q g))
  have hk : q k = q g := Classical.choose_spec (sur (q g))
  have e : coset D q (Quotient.out z) = coset D q p := Quotient.out_eq z
  obtain ⟨n,hn,he⟩ := (coset_eq D q (Quotient.out z) p).mp e
  change coset D q (D.right (Quotient.out z) k) = coset D q (D.right p g)
  rw [coset_eq]
  refine ⟨k⁻¹ * (n * g),?_,?_⟩
  · rw [map_mul,map_inv,map_mul,hn,one_mul,hk,inv_mul_cancel]
  · rw [D.right_mul,← mul_assoc,mul_inv_cancel,one_mul,← D.right_mul,he]

def quotientFrame (sur : Function.Surjective q) (i : ι) (s : S) (a : Q) :
    Reduced D q :=
  quotientRight D q sur (coset D q (D.frame i s 1)) a

theorem quotientFrame_one (sur : Function.Surjective q) (i : ι) (s : S) :
    quotientFrame D q sur i s 1 = coset D q (D.frame i s 1) := by
  unfold quotientFrame
  rw [← map_one q,quotientRight_mk,D.right_one]

theorem quotientFrame_mk (sur : Function.Surjective q) (i : ι) (s : S)
    (hi : s ∈ U.dom i) (g : G) :
    quotientFrame D q sur i s (q g) = coset D q (D.frame i s g) := by
  unfold quotientFrame
  rw [quotientRight_mk,D.equivariant i s hi,one_mul]

variable [TopologicalSpace Q]

/-- The open product quotient gives continuity of the descended frame.
Continuity of its fiber coordinate uses the quotient topology on P/N. -/
def reduceBundle (sur : Function.Surjective q) (hq : Continuous q) (ho : IsOpenMap q) :
    Principal U Q (Reduced D q) where
  proj := quotientProj D q
  fiber := quotientFiber D q
  frame := quotientFrame D q sur
  cont_proj := liftContinuous (r := kernelOrbit D q) (v := quotientProj D q) D.cont_proj
  proj_frame := by
    intro i s hi a
    obtain ⟨g,rfl⟩ := sur a
    rw [quotientFrame_mk D q sur i s hi g]
    exact D.proj_frame i s hi g
  fiber_frame := by
    intro i s hi a
    obtain ⟨g,rfl⟩ := sur a
    have hp : D.proj (D.frame i s g) ∈ U.dom i := by
      rw [D.proj_frame i s hi]
      exact hi
    rw [quotientFrame_mk D q sur i s hi g,
      quotientFiber_mk D q i (D.frame i s g) hp,D.fiber_frame i s hi]
  frame_fiber := by
    intro i z hz
    obtain ⟨p,rfl⟩ := coset_surjective D q z
    change D.proj p ∈ U.dom i at hz
    change quotientFrame D q sur i (D.proj p) (quotientFiber D q i (coset D q p)) =
      coset D q p
    rw [quotientFiber_mk D q i p hz,quotientFrame_mk D q sur i (D.proj p) hz,
      D.frame_fiber i p hz]
  cont_fiber := by
    intro i z hz
    refine descendAt (f := coset D q) (O := quotientProj D q ⁻¹' U.dom i)
      (u := fun p => q (D.fiber i p)) (v := quotientFiber D q i)
      (fun _ h => h) ((U.opens i).preimage D.cont_proj) ?_
      (fun p hp => quotientFiber_mk D q i p hp) z hz
    intro p hp
    exact (hq.tendsto (D.fiber i p)).comp (D.cont_fiber i p hp)
  cont_frame := by
    intro i s hi a
    refine descendAt (f := Prod.map (id : S → S) (⇑q))
      (O := {z : S × Q | z.1 ∈ U.dom i})
      (u := fun z : S × G => coset D q (D.frame i z.1 z.2))
      (v := fun z : S × Q => quotientFrame D q sur i z.1 z.2)
      (openFromProd ho sur) ?_ ?_ ?_ (s,a) hi
    · change IsOpen ((Prod.fst : S × G → S) ⁻¹' U.dom i)
      exact (U.opens i).preimage continuous_fst
    · rintro ⟨t,g⟩ ht
      have hc : Continuous (coset D q) := mkContinuous (kernelOrbit D q)
      exact (hc.tendsto (D.frame i t g)).comp (D.cont_frame i t ht g)
    · rintro ⟨t,g⟩ ht
      exact quotientFrame_mk D q sur i t ht g
  right := quotientRight D q sur
  right_one := by
    intro z
    obtain ⟨p,rfl⟩ := coset_surjective D q z
    rw [← map_one q,quotientRight_mk,D.right_one]
  right_mul := by
    intro z a b
    obtain ⟨p,rfl⟩ := coset_surjective D q z
    obtain ⟨g,rfl⟩ := sur a
    obtain ⟨k,rfl⟩ := sur b
    rw [quotientRight_mk D q sur p g,quotientRight_mk D q sur (D.right p g) k,
      ← map_mul q,quotientRight_mk,D.right_mul]
  over_right := by
    intro z a
    obtain ⟨p,rfl⟩ := coset_surjective D q z
    obtain ⟨g,rfl⟩ := sur a
    rw [quotientRight_mk]
    exact D.over_right p g
  equivariant := by
    intro i s hi a b
    obtain ⟨g,rfl⟩ := sur a
    obtain ⟨k,rfl⟩ := sur b
    rw [quotientFrame_mk D q sur i s hi g,quotientRight_mk,← map_mul q,
      quotientFrame_mk D q sur i s hi (g * k),D.equivariant i s hi]
  transition := fun i j s => q (D.transition i j s)
  section_rule := by
    intro i j s hi hj
    rw [quotientFrame_one D q sur j s,quotientFrame_one D q sur i s,
      quotientRight_mk,D.section_rule i j s hi hj]

end KernelQuotient

end ReductionCharts
end NzLean.HolomorphicConnections
end
