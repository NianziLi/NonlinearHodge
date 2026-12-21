import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedCurveRelations

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPoints

universe u v
variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}

/-- A curve with a reference homeomorphism. The comparison relation
uses smooth orientation-preserving changes on the fixed surface.
Allowing arbitrary reference homeomorphisms also covers the ordinary
case of the given smooth markings. -/
structure Curve (S : Type v) [TopologicalSpace S] where
  X : Type u
  [topo : TopologicalSpace X]
  [charts : ChartedSpace ℂ X]
  atlas : ComplexAtlas X
  mark : S ≃ₜ X

instance (A : Curve S) : TopologicalSpace A.X := A.topo
instance (A : Curve S) : ChartedSpace ℂ A.X := A.charts

structure Iso (o : SurfaceOrientation S) (A B : Curve S) where
  e : A.X ≃ₜ B.X
  hol : HolomorphicMap e
  inv : HolomorphicMap e.symm
  marked : MarkedMaps.Respects o A.mark B.mark e

variable {A B C : Curve.{u,v} S}

def Iso.refl (o : SurfaceOrientation S) (A : Curve S) : Iso o A A :=
  ⟨Homeomorph.refl _,MarkedMaps.hol_refl _,MarkedMaps.hol_refl _,MarkedMaps.Respects.refl _ _⟩

def Iso.symm (f : Iso o A B) : Iso o B A := ⟨f.e.symm,f.inv,f.hol,f.marked.symm⟩

def Iso.trans (f : Iso o A B) (g : Iso o B C) : Iso o A C :=
  ⟨f.e.trans g.e,MarkedMaps.hol_trans f.hol g.hol,
    MarkedMaps.hol_trans g.inv f.inv,f.marked.trans g.marked⟩

theorem Iso.unique [CompactSpace S] [T2Space S] {g : ℕ} (hg : HasGenus S g)
    (h2 : 2 ≤ g) (f k : Iso o A B) : f.e = k.e := by
  let _ : T2Space A.X := A.mark.t2Space
  let _ : CompactSpace A.X := A.mark.compactSpace
  exact MarkedMaps.unique A.atlas hg h2 _ _ _ _ f.hol k.inv f.marked k.marked

def relation (o : SurfaceOrientation S) : Setoid (Curve.{u,v} S) where
  r A B := Nonempty (Iso o A B)
  iseqv := ⟨fun a => ⟨Iso.refl o a⟩,
    fun ⟨f⟩ => ⟨f.symm⟩,fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

abbrev Classes (o : SurfaceOrientation S) := Quotient (relation.{u,v} o)

def classOf (o : SurfaceOrientation S) (A : Curve.{u,v} S) : Classes.{u,v} o :=
  Quotient.mk (relation o) A

theorem class_eq : classOf o A = classOf o B ↔ Nonempty (Iso o A B) :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := relation o) (a := A) (b := B) h⟩

structure Pointed (S : Type v) [TopologicalSpace S] where
  curve : Curve.{u,v} S
  point : curve.X

def pointedRelation (o : SurfaceOrientation S) : Setoid (Pointed.{u,v} S) where
  r x y := ∃ f : Iso o x.curve y.curve, f.e x.point = y.point
  iseqv := by
    constructor
    · intro x
      exact ⟨Iso.refl o x.curve,rfl⟩
    · intro x y h
      obtain ⟨f,hf⟩ := h
      exact ⟨f.symm,f.e.symm_apply_eq.mpr hf.symm⟩
    · intro x y z h k
      obtain ⟨f,hf⟩ := h
      obtain ⟨g,hg⟩ := k
      exact ⟨f.trans g,(congrArg g.e hf).trans hg⟩

abbrev Total (o : SurfaceOrientation S) := Quotient (pointedRelation.{u,v} o)

def pointOf (o : SurfaceOrientation S) (A : Curve.{u,v} S) (x : A.X) : Total.{u,v} o :=
  Quotient.mk (pointedRelation o) ⟨A,x⟩

def forget (o : SurfaceOrientation S) : Total.{u,v} o → Classes.{u,v} o :=
  Quotient.map (sa := pointedRelation o) (sb := relation o) Pointed.curve
    (fun _ _ ⟨f,_⟩ => ⟨f⟩)

theorem forget_point (o : SurfaceOrientation S) (A : Curve S) (x : A.X) :
    forget o (pointOf o A x) = classOf o A := rfl

theorem point_eq {x : A.X} {y : B.X} :
    pointOf o A x = pointOf o B y ↔ ∃ f : Iso o A B, f.e x = y :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := pointedRelation o) (a := ⟨A,x⟩) (b := ⟨B,y⟩) h⟩

def inclusion (o : SurfaceOrientation S) (A : Curve S) :
    A.X → {z // forget o z = classOf o A} :=
  fun x => ⟨pointOf o A x,rfl⟩

theorem inclusion_surjective (o : SurfaceOrientation S) (A : Curve S) :
    Function.Surjective (inclusion o A) := by
  rintro ⟨z,hz⟩
  induction z using Quotient.ind with
  | _ w =>
    obtain ⟨f⟩ := class_eq.mp (show classOf o w.curve = classOf o A from hz)
    exact ⟨f.e w.point,Subtype.ext (point_eq.mpr ⟨f,rfl⟩).symm⟩

/-- The pointed quotient has exactly the given curve as its set-theoretic
fiber. Injectivity uses rigidity of marked automorphisms. -/
theorem inclusion_bijective [CompactSpace S] [T2Space S] {g : ℕ} (hg : HasGenus S g)
    (h2 : 2 ≤ g) (o : SurfaceOrientation S) (A : Curve S) :
    Function.Bijective (inclusion o A) := by
  refine ⟨?_,inclusion_surjective o A⟩
  intro x y h
  obtain ⟨f,hf⟩ := point_eq.mp (congrArg Subtype.val h)
  rw [Iso.unique hg h2 f (Iso.refl o A)] at hf
  exact hf

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPoints
end
