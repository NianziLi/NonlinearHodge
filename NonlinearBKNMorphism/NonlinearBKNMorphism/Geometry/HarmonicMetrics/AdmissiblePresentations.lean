import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdmissibleSpan
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy

/-! # The category of admissible maps between presentations of monodromy, §5.22 -/

noncomputable section
open CategoryTheory Set
namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

universe u
variable (Γ : Type u) [Group Γ]

/-- Input from reductive algebraic groups. The joint monodromy closure
supplies a dense common group with projection maps. No compatibility of
the two maps to a middle group is assumed in this field. -/
structure Groups where
  Index : Type (u+1)
  G : Index → Type u
  [group : ∀ i, Group (G i)]
  [zariski : ∀ i, TopologicalSpace (G i)]
  ρ : ∀ i, Γ →* G i
  permitted {i j} : (G i →* G j) → Prop
  id_mem (i) : permitted (MonoidHom.id (G i))
  comp_mem {i j k} {a : G i →* G j} {b : G j →* G k} :
    permitted a → permitted b → permitted (b.comp a)
  commutes {i j} (a : G i →* G j) (ha : permitted a) : a.comp (ρ i) = ρ j
  diagonal {i j} (a b : G i →* G j) (ha : permitted a) (hb : permitted b) :
    IsClosed {t | a t = b t}
  joint (i j) : ∃ l, ∃ a : G l →* G i, ∃ b : G l →* G j,
    permitted a ∧ permitted b ∧ DenseRange (ρ l)

attribute [instance] Groups.group Groups.zariski
variable {Γ} (R : Groups Γ)

theorem dense_agreement {i j : R.Index} (dense : DenseRange (R.ρ i)) (a b : R.G i →* R.G j)
    (ha : R.permitted a) (hb : R.permitted b) : a = b := by
  apply MonoidHom.ext
  intro x
  apply closure_minimal (t := {x | a x = b x}) _ (R.diagonal a b ha hb) (dense x)
  rintro _ ⟨γ,rfl⟩
  exact DFunLike.congr_fun ((R.commutes a ha).trans (R.commutes b hb).symm) γ

structure Object where
  i : R.Index
  fiber : ComplexManifold.{u}
  [action : MulAction (R.G i) fiber.carrier]
  holomorphicAction (g : R.G i) :
    MDifferentiable (modelWithCornersSelf ℂ fiber.model) (modelWithCornersSelf ℂ fiber.model)
      (fun x : fiber.carrier => g • x)

attribute [instance] Object.action

/-- The algebraic span is existential, so choices of witness do not
change the morphism in the category. -/
def Admissible (X Y : Object R) (f : X.fiber.carrier → Y.fiber.carrier) : Prop :=
  ∃ i, ∃ p : R.G i →* R.G X.i, ∃ q : R.G i →* R.G Y.i,
    R.permitted p ∧ R.permitted q ∧ ∀ t x, f (p t • x) = q t • f x

/-- An admissible map has a witness with Zariski-dense monodromy. We
may refine any witness by a dense presentation projecting to it. -/
theorem Admissible.exists_dense_span {X Y : Object R}
    {f : X.fiber.carrier → Y.fiber.carrier} (h : Admissible R X Y f) :
    ∃ i, ∃ p : R.G i →* R.G X.i, ∃ q : R.G i →* R.G Y.i,
      DenseRange (R.ρ i) ∧ R.permitted p ∧ R.permitted q ∧ ∀ t x, f (p t • x) = q t • f x := by
  obtain ⟨i, p, q, hp, hq, equivariant⟩ := h
  obtain ⟨j, a, _, ha, _, dense⟩ := R.joint i i
  exact ⟨j, p.comp a, q.comp a, dense, R.comp_mem ha hp, R.comp_mem ha hq,
    fun t x => equivariant (a t) x⟩

theorem admissible_id (X : Object R) : Admissible R X X id :=
  ⟨X.i, MonoidHom.id _, MonoidHom.id _, R.id_mem _, R.id_mem _, fun _ _ => rfl⟩

theorem admissible_comp {X Y Z : Object R} {f : X.fiber.carrier → Y.fiber.carrier}
    {g : Y.fiber.carrier → Z.fiber.carrier}
    (hf : Admissible R X Y f) (hg : Admissible R Y Z g) :
    Admissible R X Z (g ∘ f) := by
  obtain ⟨i, p, q, hp, hq, hf⟩ := hf
  obtain ⟨j, r, s, hr, hs, hg⟩ := hg
  obtain ⟨l, a, b, ha, hb, dense⟩ := R.joint i j
  have middle := dense_agreement R dense (q.comp a) (r.comp b)
    (R.comp_mem ha hq) (R.comp_mem hb hr)
  refine ⟨l, p.comp a, s.comp b, R.comp_mem ha hp, R.comp_mem hb hs, ?_⟩
  intro t x
  change g (f (p (a t) • x)) = s (b t) • g (f x)
  rw [hf, show q (a t) = r (b t) from DFunLike.congr_fun middle t, hg]

theorem equivariant_monodromy {X Y : Object R} {f : X.fiber.carrier → Y.fiber.carrier}
    (hf : Admissible R X Y f) (γ : Γ) (x : X.fiber.carrier) :
    f (R.ρ X.i γ • x) = R.ρ Y.i γ • f x := by
  obtain ⟨i,p,q,hp,hq,he⟩ := hf
  exact (show p (R.ρ i γ) = R.ρ X.i γ from DFunLike.congr_fun (R.commutes p hp) γ) ▸
    (show q (R.ρ i γ) = R.ρ Y.i γ from DFunLike.congr_fun (R.commutes q hq) γ) ▸ he (R.ρ i γ) x

structure Hom (X Y : Object R) where
  map : ComplexManifold.HolomorphicMap X.fiber Y.fiber
  admissible : Admissible R X Y map

@[ext] theorem Hom.ext {X Y : Object R} {f g : Hom R X Y}
    (h : ∀ x, f.map x = g.map x) : f = g := by
  cases f; cases g
  congr 1
  exact ComplexManifold.HolomorphicMap.ext h

instance : Category (Object R) where
  Hom := Hom R
  id X := ⟨⟨id,mdifferentiable_id⟩,admissible_id R X⟩
  comp f g := ⟨⟨g.map ∘ f.map,g.map.holomorphic.comp f.map.holomorphic⟩,
    admissible_comp R (f := f.map) (g := g.map) f.admissible g.admissible⟩
  id_comp _ := Hom.ext R fun _ => rfl
  comp_id _ := Hom.ext R fun _ => rfl
  assoc _ _ _ := Hom.ext R fun _ => rfl

def fiberFunctor : Object R ⥤ ComplexManifold.{u} where
  obj X := X.fiber
  map f := f.map
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (fiberFunctor R).Faithful where
  map_injective h := Hom.ext R (fun x => congrArg (fun f => ComplexManifold.HolomorphicMap.toFun f x) h)

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
