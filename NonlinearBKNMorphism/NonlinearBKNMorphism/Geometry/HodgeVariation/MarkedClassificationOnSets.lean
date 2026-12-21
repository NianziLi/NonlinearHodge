import NonlinearBKNMorphism.Geometry.HodgeVariation.PointedMarkedCurves
import NonlinearBKNMorphism.Geometry.HodgeVariation.GlueMarkedComparisons

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPoints
open MarkedGluing

universe u v
variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S]
  {B : Type*} {Y : Type u} [TopologicalSpace Y] {p : Y → B}
  [∀ b, ChartedSpace ℂ (Fiber p b)] (o : SurfaceOrientation S)
  (hx : ∀ b, ComplexAtlas (Fiber p b)) (m : ∀ b, S ≃ₜ Fiber p b)

/-- A marked fiber of the given family. -/
def curve (b : B) : Curve.{u,v} S where
  X := Fiber p b
  atlas := hx b
  mark := m b

def classifier (b : B) : Classes.{u,v} o := classOf o (curve hx m b)

def imagePoint (y : Y) : Total.{u,v} o :=
  pointOf o (curve hx m (p y)) (⟨y,rfl⟩ : Fiber p (p y))

def toPullback (y : Y) : Pullback (forget o) (classifier o hx m) :=
  ⟨(p y,imagePoint o hx m y),rfl⟩

theorem toPullback_fiber (b : B) (y : Fiber p b) :
    (toPullback o hx m y.val).val = (b,pointOf o (curve hx m b) y) := by
  rcases y with ⟨y,rfl⟩
  rfl

variable [CompactSpace S] [T2Space S] {g : ℕ}

theorem toPullback_bijective (hg : HasGenus S g) (h2 : 2 ≤ g) :
    Function.Bijective (toPullback o hx m) := by
  have inj (b : B) (y z : Fiber p b) (h : imagePoint o hx m y.val = imagePoint o hx m z.val) :
      y = z := by
    apply (inclusion_bijective hg h2 o (curve hx m b)).1
    apply Subtype.ext
    have h₁ : imagePoint o hx m y.val = pointOf o (curve hx m b) y :=
      congrArg Prod.snd (toPullback_fiber o hx m b y)
    have h₂ : imagePoint o hx m z.val = pointOf o (curve hx m b) z :=
      congrArg Prod.snd (toPullback_fiber o hx m b z)
    exact h₁.symm.trans (h.trans h₂)
  constructor
  · intro y z h
    have he : p z = p y := congrArg (fun w => w.val.1) h.symm
    exact congrArg Subtype.val (inj (p y) ⟨y,rfl⟩ ⟨z,he⟩ (congrArg (fun w => w.val.2) h))
  · rintro ⟨⟨b,z⟩,hz⟩
    obtain ⟨y,hy⟩ := inclusion_surjective o (curve hx m b) ⟨z,hz⟩
    refine ⟨(y : Fiber p b).val,Subtype.ext ?_⟩
    exact (toPullback_fiber o hx m b y).trans
      (congrArg (fun w => (b,w.val)) hy)

/-- A marked comparison with the pointed quotient is required to come,
on each fiber, from a marked biholomorphism to some representative.
Neither the representative nor the base map is fixed by this predicate. -/
def Matches (φ : B → Classes.{u,v} o) (e : Y ≃ Pullback (forget o) φ) : Prop :=
  (∀ y, (e y).val.1 = p y) ∧
  ∀ b, ∃ A : Curve.{u,v} S, classOf o A = φ b ∧
    ∃ f : Iso o (curve hx m b) A, ∀ y : Fiber p b,
      (e y.val).val.2 = pointOf o A (f.e y)

omit [CompactSpace S] [T2Space S] in
theorem matches_value {φ : B → Classes.{u,v} o} {e : Y ≃ Pullback (forget o) φ}
    (he : Matches o hx m φ e) :
    φ = classifier o hx m ∧ ∀ y, (e y).val = (p y,imagePoint o hx m y) := by
  constructor
  · funext b
    obtain ⟨A,hA,f,-⟩ := he.2 b
    exact hA.symm.trans (class_eq.mpr ⟨f⟩).symm
  · intro y
    obtain ⟨A,_,f,hf⟩ := he.2 (p y)
    exact Prod.ext (he.1 y)
      ((hf ⟨y,rfl⟩).trans (point_eq.mpr ⟨f,rfl⟩).symm)

/-- Classification on underlying sets for the quotient of marked curves
and its pointed quotient. Holomorphic structure on the quotient is a
separate question. -/
theorem classifyOnSets (hg : HasGenus S g) (h2 : 2 ≤ g) :
    (∀ φ : B → Classes.{u,v} o, (∃ e, Matches o hx m φ e) ↔ φ = classifier o hx m) ∧
    (∀ (φ : B → Classes.{u,v} o) (e f : Y ≃ Pullback (forget o) φ),
      Matches o hx m φ e → Matches o hx m φ f → e = f) := by
  constructor
  · intro φ
    constructor
    · rintro ⟨e,he⟩
      exact (matches_value o hx m he).1
    · rintro rfl
      refine ⟨Equiv.ofBijective _ (toPullback_bijective o hx m hg h2),
        fun _ => rfl,fun b => ⟨curve hx m b,rfl,Iso.refl o _,fun y => ?_⟩⟩
      exact congrArg Prod.snd (toPullback_fiber o hx m b y)
  · intro φ e f he hf
    apply Equiv.ext
    intro y
    exact Subtype.ext (((matches_value o hx m he).2 y).trans ((matches_value o hx m hf).2 y).symm)

variable {T : Type*} {Z : Type u} [TopologicalSpace Z] {q : Z → T}
  [∀ t, ChartedSpace ℂ (Fiber q t)]

omit [CompactSpace S] [T2Space S] in
theorem comparison_class (hz : ∀ t, ComplexAtlas (Fiber q t))
    (n : ∀ t, S ≃ₜ Fiber q t) (φ : B → T)
    (hφ : ∀ b, Nonempty (Comparison o m n φ b)) :
    classifier o hx m = classifier o hz n ∘ φ := by
  funext b
  obtain ⟨c⟩ := hφ b
  exact class_eq.mpr ⟨⟨c.e,c.hol,c.inv,c.mark⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPoints
end
