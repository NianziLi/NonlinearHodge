import NonlinearBKNMorphism.Geometry.FlatBundles.MonodromyAssociatedBundle
import Mathlib.CategoryTheory.Types.Basic

/-! Proposition 5.22, the source category for the faithful Simpson functor.
We work with Definition 5.20, with no choices of a common reductive
group attached to the morphisms. The remaining analytic assertion
concerns the effect of these morphisms on the Simpson operators. -/

noncomputable section

open CategoryTheory NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.AdmissibleCategory

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
variable {B : KahlerBase.{u}} {X Y Z : ReductiveOfKahlerType B}

/-- Project the closure of the triple monodromy onto the two outer
factors. The middle factor obtained by lifting is the same in both
adjacent pairs. This argument allows disconnected closures. -/
theorem lift_middle (X Y Z : ReductiveOfKahlerType B)
    (p : Ambient X Z) (hp : p ∈ jointMonodromyClosure X Z) :
    ∃ y : LinearUnits Y.G.n, (p.1,y) ∈ jointMonodromyClosure X Y ∧
      (y,p.2) ∈ jointMonodromyClosure Y Z := by
  let D := ((Y.G.subgroup.subtype.comp Y.ρ).prod (pairedMonodromy X Z)).range
  let e := pairCoords (entries (n := Y.G.n)) (productEntries (n := X.G.n) (m := Z.G.n))
  have hs : Prod.snd '' (D : Set (LinearUnits Y.G.n × Ambient X Z)) =
      ((pairedMonodromy X Z).range : Set (Ambient X Z)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
      exact ⟨γ,rfl⟩
    · rintro _ ⟨γ,rfl⟩
      exact ⟨_,⟨γ,rfl⟩,rfl⟩
  have hq : p ∈ Prod.snd '' zar e (D : Set (LinearUnits Y.G.n × Ambient X Z)) := by
    unfold e productEntries
    rw [project_snd (linearUnitCoordinates Y.G.n)
      ((linearUnitCoordinates X.G.n).prod (linearUnitCoordinates Z.G.n)) D,hs]
    exact hp
  obtain ⟨⟨y,p⟩,ht,rfl⟩ := hq
  refine ⟨y,?_,?_⟩
  · have h : PolyMap e productEntries
        (fun z : LinearUnits Y.G.n × Ambient X Z => (z.2.1,z.1)) := by
      rintro (i|i)
      · exact poly_var e (.inr (.inl i))
      · exact poly_var e (.inl i)
    exact h.maps_zar (x := (y,p)) (D := D) (E := ((pairedMonodromy X Y).range : Set (Ambient X Y)))
      (by rintro _ ⟨γ,rfl⟩;exact subset_zar _ _ (Set.mem_range_self γ)) ht
  · have h : PolyMap e productEntries
        (fun z : LinearUnits Y.G.n × Ambient X Z => (z.1,z.2.2)) := by
      rintro (i|i)
      · exact poly_var e (.inl i)
      · exact poly_var e (.inr (.inr i))
    exact h.maps_zar (x := (y,p)) (D := D) (E := ((pairedMonodromy Y Z).range : Set (Ambient Y Z)))
      (by rintro _ ⟨γ,rfl⟩;exact subset_zar _ _ (Set.mem_range_self γ)) ht

def identity (X : ReductiveOfKahlerType B) : FlatMorphism X X :=
  ⟨⟨id,mdifferentiable_id⟩,fun _ _ => rfl⟩

def compose (F : FlatMorphism X Y) (G : FlatMorphism Y Z) : FlatMorphism X Z where
  ψ := ⟨G.ψ ∘ F.ψ,G.ψ.holomorphic.comp F.ψ.holomorphic⟩
  equivariant γ y := by
    change G.ψ (F.ψ (X.act (X.ρ γ) y)) = Z.act (Z.ρ γ) (G.ψ (F.ψ y))
    rw [F.equivariant,G.equivariant]

theorem identity_admissible (X : ReductiveOfKahlerType B) :
    IsAdmissible (identity X) := by
  have h : X.G.Algebraic X.G (MonoidHom.id _) := by
    intro i
    exact ⟨MvPolynomial.X i,fun g => (MvPolynomial.eval_X i).symm⟩
  exact ⟨X.G,X.ρ,MonoidHom.id _,MonoidHom.id _,X.reductive,h,h,rfl,rfl,fun _ _ => rfl⟩

theorem compose_admissible {F : FlatMorphism X Y} {G : FlatMorphism Y Z}
    (hF : IsAdmissible F) (hG : IsAdmissible G) : IsAdmissible (compose F G) := by
  apply admissible
  intro p v
  obtain ⟨y,hxy,hyz⟩ := lift_middle X Y Z p.val p.property
  let q : jointMonodromyClosure X Y := ⟨(p.val.1,y),hxy⟩
  let r : jointMonodromyClosure Y Z := ⟨(y,p.val.2),hyz⟩
  exact (congrArg G.ψ (joint_equivariant hF q v)).trans
    (joint_equivariant hG r (F.ψ v))

instance : Category.{u} (ReductiveOfKahlerType B) where
  Hom X Y := {F : FlatMorphism X Y // IsAdmissible F}
  id X := ⟨identity X,identity_admissible X⟩
  comp F G := ⟨compose F.val G.val,compose_admissible F.property G.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def translate (X : ReductiveOfKahlerType B) (γ : B.PiOne)
    (p : B.Cover × X.Y.carrier) : B.Cover × X.Y.carrier :=
  (B.deck γ p.1,X.act (X.ρ γ) p.2)

theorem translate_one (X : ReductiveOfKahlerType B) (p : B.Cover × X.Y.carrier) :
    translate X 1 p = p := by
  rcases p with ⟨⟨s,c⟩,v⟩
  unfold translate ReductiveOfKahlerType.act
  rw [map_one,map_one]
  change ((⟨s,𝟙 B.s₀ ≫ c⟩ : B.Cover),v) = _
  rw [Category.id_comp]

theorem translate_mul (X : ReductiveOfKahlerType B) (γ δ : B.PiOne)
    (p : B.Cover × X.Y.carrier) :
    translate X (γ*δ) p = translate X γ (translate X δ p) := by
  rcases p with ⟨⟨s,c⟩,v⟩
  unfold translate ReductiveOfKahlerType.act
  rw [map_mul,map_mul]
  apply Prod.ext
  · rcases γ with ⟨g,g',_,_⟩
    rcases δ with ⟨d,d',_,_⟩
    change (⟨s,(g' ≫ d') ≫ c⟩ : B.Cover) = ⟨s,g' ≫ (d' ≫ c)⟩
    rw [Category.assoc]
  · rfl

def diagonalSetoid (X : ReductiveOfKahlerType B) : Setoid (B.Cover × X.Y.carrier) where
  r := X.diagonal
  iseqv := by
    constructor
    · intro p
      exact ⟨1,(translate_one X p).symm⟩
    · rintro p _ ⟨γ,rfl⟩
      refine ⟨γ⁻¹,?_⟩
      change p = translate X γ⁻¹ (translate X γ p)
      rw [← translate_mul,inv_mul_cancel,translate_one]
    · rintro p _ _ ⟨γ,rfl⟩ ⟨δ,rfl⟩
      exact ⟨δ*γ,(translate_mul X δ γ p).symm⟩

theorem deck_free (p : B.Cover) (γ : B.PiOne) (h : B.deck γ p = p) : γ = 1 := by
  rcases p with ⟨s,c⟩
  rcases γ with ⟨g,g',hh,_⟩
  change (⟨s,g' ≫ c⟩ : B.Cover) = ⟨s,c⟩ at h
  have he : g' ≫ c = c := eq_of_heq (Sigma.mk.inj h).2
  have hi : g' = 𝟙 B.s₀ := (cancel_mono c).mp (he.trans (Category.id_comp c).symm)
  rw [hi,Category.comp_id] at hh
  subst g
  subst g'
  rfl

theorem bracket_injective (X : ReductiveOfKahlerType B) (p : B.Cover) :
    Function.Injective (X.bracket p) := by
  intro v w h
  have he : (⟦(p,v)⟧ : Quotient (diagonalSetoid X)) = ⟦(p,w)⟧ := h
  obtain ⟨γ,hγ⟩ := Quotient.exact he
  change (p,w) = translate X γ (p,v) at hγ
  have hg := deck_free p γ (congrArg Prod.fst hγ.symm)
  rw [hg,translate_one] at hγ
  exact (congrArg Prod.snd hγ).symm

theorem onTotal_injective (X Y : ReductiveOfKahlerType B) :
    Function.Injective (fun F : FlatMorphism X Y => F.onTotal) := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩ h
  let p : B.Cover := ⟨B.s₀,𝟙 _⟩
  have he : f = g := ComplexManifold.HolomorphicMap.ext fun y =>
    bracket_injective Y p (congrFun h (X.bracket p y))
  cases he
  rfl

/-- The underlying functions are the actual maps on the path-class
suspensions. Their equality detects admissible morphisms. -/
def totalFunctor (B : KahlerBase.{u}) : ReductiveOfKahlerType B ⥤ Type u where
  obj X := X.Total
  map F := ↾F.val.onTotal
  map_id X := by
    ext x
    exact Quot.inductionOn x fun _ => rfl
  map_comp F G := by
    ext x
    exact Quot.inductionOn x fun _ => rfl

instance (B : KahlerBase.{u}) : (totalFunctor B).Faithful where
  map_injective {X Y F G} h := by
    apply Subtype.ext
    apply onTotal_injective X Y
    funext x
    exact ConcreteCategory.congr_hom h x

/-- The source category of Proposition 5.22. No presentation of an
auxiliary span is retained by an arrow. The formulas for identities
and composition hold on the actual quotient. -/
theorem admissibleSuspensions (B : KahlerBase.{u}) :
    (∀ X : ReductiveOfKahlerType B, IsAdmissible (identity X)) ∧
    (∀ {X Y Z : ReductiveOfKahlerType B} (F : FlatMorphism X Y) (G : FlatMorphism Y Z),
      IsAdmissible F → IsAdmissible G → IsAdmissible (compose F G)) ∧
    (totalFunctor B).Faithful ∧
    (∀ X : ReductiveOfKahlerType B, ∀ p, Function.Injective (X.bracket p)) ∧
    (∀ {X Y : ReductiveOfKahlerType B} (F : X ⟶ Y) (p : B.Cover) (v : X.Y.carrier),
      (totalFunctor B).map F (X.bracket p v) = Y.bracket p (F.val.ψ v)) ∧
    ∀ {X Y : ReductiveOfKahlerType B} (F : X ⟶ Y) (q : X.Total),
      Y.projection ((totalFunctor B).map F q) = X.projection q :=
  ⟨identity_admissible,fun _ _ hF hG => compose_admissible hF hG,
    inferInstance,bracket_injective,fun _ _ _ => rfl,fun F q => F.val.overBase q⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics.AdmissibleCategory
end
