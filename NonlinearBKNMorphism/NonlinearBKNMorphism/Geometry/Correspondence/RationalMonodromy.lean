import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveMonodromy

/-!
# One rational chart on each projective orbit suffices

A polynomial lift over a single nonempty principal open may have
exceptional points. Translate the argument of each orbit so the
point being tested lies on the available open. Compensate by changing
the holomorphic map between the fibers. The transformed map still
has closed projective graph, so the equations at the translated point
follow by localization in the matrix coordinate rings.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open AffineCoordinates Equivariance JointAuxiliary
open scoped Manifold ContDiff Topology
open Set

namespace NonlinearBKNMorphism.ProjectiveMonodromy
universe u

section Localization

variable {A B I J E F : Type} {X Y : Type*}
    {a : A → E → ℂ} {b : B → F → ℂ} {s : A → ℂ} {t : B → ℂ}
    {x : A} {y : B}

/-- Local polynomial homogeneous coordinates at one group point. -/
def Patch (a : A → E → ℂ) (r : A → I → ℂ) (x : A) : Prop :=
  ∃ (s : A → ℂ) (p : A → I → ℂ),
    IsPoly a s ∧ s x ≠ 0 ∧ (∀ i, IsPoly a (fun z => p z i)) ∧
    ∀ z, s z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ p z = c • r z

theorem Patch.precompose {r : A → I → ℂ} {f : B → A}
    (h : Patch a r (f y)) (hf : PolyMap b a f) : Patch b (r ∘ f) y := by
  obtain ⟨s,p,hs,hy,hp,he⟩ := h
  exact ⟨s ∘ f,p ∘ f,hs.comp hf,hy,fun i => (hp i).comp hf,fun z hz => he _ hz⟩

private theorem on_open {r p : A → I → ℂ} (hp : ∀ i, IsPoly a (fun z => p z i))
    (he : ∀ z, s z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ p z = c • r z) :
    LocalCoordinates (fun z : {z // s z ≠ 0} => a z.val) (fun z => r z.val) := by
  intro _
  refine ⟨fun _ => 1,fun z => p z.val,poly_const _ _,one_ne_zero,?_,fun z _ => he _ z.property⟩
  intro i
  obtain ⟨P,hP⟩ := hp i
  exact ⟨P,fun z => hP z.val⟩

private theorem restrict_closure {C : Set (A × B)}
    (h : (x,y) ∈ zar (pairCoords a b) C)
    (hs : IsPoly a s) (ht : IsPoly b t) (hx : s x ≠ 0) (hy : t y ≠ 0) :
    (⟨x,hx⟩,⟨y,hy⟩) ∈ zar (pairCoords
      (fun z : {z // s z ≠ 0} => a z.val) (fun z : {z // t z ≠ 0} => b z.val))
      {w | (w.1.val,w.2.val) ∈ C} := by
  intro P hP
  have hf : PolyMap (pairCoords a b) a Prod.fst := fun i => poly_var _ (Sum.inl i)
  have hg : PolyMap (pairCoords a b) b Prod.snd := fun i => poly_var _ (Sum.inr i)
  have ha : IsPoly (pairCoords a b) (fun z => MvPolynomial.eval (pairCoords a b z) P) :=
    ⟨P,fun _ => rfl⟩
  have hu : s x * t y * MvPolynomial.eval (pairCoords a b (x,y)) P = 0 := by
    apply (((hs.comp hf).mul (ht.comp hg)).mul ha).zero_on _ h
    rintro ⟨u,v⟩ huv
    by_cases h₁ : s u = 0
    · exact mul_eq_zero.mpr (.inl (mul_eq_zero.mpr (.inl h₁)))
    by_cases h₂ : t v = 0
    · exact mul_eq_zero.mpr (.inl (mul_eq_zero.mpr (.inr h₂)))
    exact mul_eq_zero.mpr (.inr (hP (⟨u,h₁⟩,⟨v,h₂⟩) huv))
  exact (mul_eq_zero.mp hu).resolve_left (mul_ne_zero hx hy)

variable [Fintype I] [Fintype J] [TopologicalSpace X] [TopologicalSpace Y]

private theorem test_patch {u : X → V I} {v : Y → V J} {ψ : X → Y}
    {r : A → X} {l : B → Y} (hm : ProjectiveCase u v ψ)
    (hr : Patch a (fun z => (u (r z)).ofLp) x)
    (hl : Patch b (fun z => (v (l z)).ofLp) y)
    (h : (x,y) ∈ zar (pairCoords a b) {z | ψ (r z.1) = l z.2}) :
    ψ (r x) = l y := by
  obtain ⟨s,p,hs,hx,hp,he⟩ := hr
  obtain ⟨t,q,ht,hy,hq,hf⟩ := hl
  have hz := restrict_closure h hs ht hx hy
  have hw := closed_chart (r := fun z : {z // s z ≠ 0} => r z.val)
    (t := fun z : {z // t z ≠ 0} => l z.val) (Or.inr hm)
    (on_open hp he) (on_open hq hf)
  exact hw.le hz

end Localization


variable {K : KahlerBase.{u}} {L M : ReductiveOfKahlerType K} {I J : Type}
    [Fintype I] [Fintype J]

/-- At each fiber point it suffices that some nonempty principal open
in the group admits a polynomial representative of this one orbit. -/
def RationalOrbits (c : Coordinates L.Y I) : Prop :=
  ∀ y : L.Y.carrier, ∃ g, Patch L.G.coord (fun a => (c.lift (L.act a y)).ofLp) g

theorem RegularOrbits.rational {c : Coordinates L.Y I} (h : RegularOrbits (L := L) c) :
    RationalOrbits (L := L) c := fun y => ⟨1,h y 1⟩

private theorem left_poly (H : ReductiveGroup) (g : H.Points) :
    PolyMap H.coord H.coord (fun x => g * x) := by
  intro i
  obtain ⟨P,hP⟩ := (linearUnitCoordinates H.n).left g.val i
  exact ⟨P,fun x => hP x.val⟩

theorem RationalOrbits.shift {c : Coordinates L.Y I} (h : RationalOrbits (L := L) c)
    (y : L.Y.carrier) (x : L.G.Points) :
    ∃ a, Patch L.G.coord (fun t => (c.lift (L.act (a*t) y)).ofLp) x := by
  obtain ⟨g,hg⟩ := h y
  let a := g * x⁻¹
  have he : a * x = g := by simp [a]
  refine ⟨a,?_⟩
  have hx : Patch L.G.coord (fun t => (c.lift (L.act t y)).ofLp) (a * x) := by
    rw [he]
    exact hg
  exact Patch.precompose (f := fun t => a * t) (r := fun t => (c.lift (L.act t y)).ofLp) hx (left_poly L.G a)

private theorem act_mul (L : ReductiveOfKahlerType K) (g h : L.G.Points)
    (y : L.Y.carrier) : L.act (g*h) y = L.act g (L.act h y) := by
  unfold ReductiveOfKahlerType.act
  rw [map_mul]
  rfl

private theorem act_inv (L : ReductiveOfKahlerType K) (g : L.G.Points)
    (y : L.Y.carrier) : L.act g⁻¹ (L.act g y) = y := by
  rw [← act_mul,inv_mul_cancel]
  unfold ReductiveOfKahlerType.act
  rw [map_one]
  rfl

private def twist (f : FlatMorphism L M) (a : L.G.Points) (b : M.G.Points) :
    ComplexManifold.HolomorphicMap L.Y M.Y where
  toFun := M.act b ∘ f.ψ.toFun ∘ L.act a⁻¹
  holomorphic :=
    (show ComplexManifold.HolomorphicMap M.Y M.Y from (M.action b).asIso.hom).holomorphic.comp
      (f.ψ.holomorphic.comp
        (show ComplexManifold.HolomorphicMap L.Y L.Y from (L.action a⁻¹).asIso.hom).holomorphic)

variable [CompactSpace L.Y.carrier]

/-- Translate each group independently and change the holomorphic
graph accordingly. The point being tested may lie outside both original
polynomial patches. -/
theorem rational_joint (c : Coordinates L.Y I) (d : Coordinates M.Y J)
    (hc : RationalOrbits (L := L) c) (hd : RationalOrbits (L := M) d)
    (f : FlatMorphism L M) : JointEquivariant f := by
  intro g y
  obtain ⟨a,ha⟩ := hc.shift y (proj₁ L M g)
  obtain ⟨b,hb⟩ := hd.shift (f.ψ y) (proj₂ L M g)
  let r := fun t => L.act (a*t) y
  let l := fun t => M.act (b*t) (f.ψ y)
  have hh (p : L.G.Points) (q : M.G.Points) :
      twist f a b (r p) = l q ↔ f.ψ (L.act p y) = M.act q (f.ψ y) := by
    change M.act b (f.ψ (L.act a⁻¹ (L.act (a*p) y))) = M.act (b*q) (f.ψ y) ↔ _
    rw [act_mul,act_inv,act_mul]
    exact (Function.LeftInverse.injective (act_inv M b)).eq_iff
  apply (hh _ _).mp
  apply test_patch (r := r) (l := l) (projective_map c d (twist f a b)) ha hb
  intro P hP
  apply g.property P
  rintro _ ⟨γ,rfl⟩
  exact hP (L.ρ γ,M.ρ γ) ((hh _ _).mpr (f.equivariant γ y))


/-- No global algebraic action or analytification data is required.
The resulting comparison sends an admissible map to the ordinary
map of the path quotients. -/
def rationalEquiv (c : Coordinates L.Y I) (d : Coordinates M.Y J)
    (hc : RationalOrbits (L := L) c) (hd : RationalOrbits (L := M) d) :
    Admissible.Hom L M ≃ FlatMorphism L M where
  toFun := Subtype.val
  invFun f := ⟨f,admissible (rational_joint c d hc hd f)⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Graphs.Suspension

variable [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]

def rationalFlatEquiv (c : Coordinates L.Y I) (d : Coordinates M.Y J)
    (hc : RationalOrbits (L := L) c) (hd : RationalOrbits (L := M) d) :
    Admissible.Hom L M ≃ PathCover.FlatMaps L M :=
  (rationalEquiv c d hc hd).trans (PathCover.flatEquiv L M)

theorem rationalFlatEquiv_apply (c : Coordinates L.Y I) (d : Coordinates M.Y J)
    (hc : RationalOrbits (L := L) c) (hd : RationalOrbits (L := M) d) (f : Admissible.Hom L M) :
    rationalFlatEquiv c d hc hd f = PathCover.admissibleEmbedding L M f := rfl

end NonlinearBKNMorphism.ProjectiveMonodromy
