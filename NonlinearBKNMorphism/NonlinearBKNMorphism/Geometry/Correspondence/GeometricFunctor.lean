import NonlinearBKNMorphism.Geometry.Correspondence.ReductiveFunctor
import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonRealized

/-!
# Theorem 1.4 with holomorphic total spaces

On the full subcategory with nonempty fibers, the projection of each
suspension is surjective. All objects have holomorphic realizations.
The construction of an arrow uses the corresponding morphism from
Proposition 5.22 of the first paper, without a choice on that arrow.
-/

noncomputable section
open CategoryTheory NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms

namespace NonlinearBKNMorphism.Graphs.Suspension

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 6

/-- Nonlinear flat suspensions with a nonempty typical fiber. -/
structure FlatBundle (K : KahlerBase.{0}) where
  base : ReductiveOfKahlerType K
  [nonempty : Nonempty base.Y.carrier]

attribute [instance] FlatBundle.nonempty

namespace FlatBundle

variable {K : KahlerBase.{0}}

instance : Category.{0} (FlatBundle K) where
  Hom X Y := X.base ⟶ Y.base
  id X := 𝟙 X.base
  comp f g := f ≫ g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def forget (K : KahlerBase.{0}) : FlatBundle K ⥤ ReductiveOfKahlerType K where
  obj X := X.base
  map f := f

instance : (forget K).Faithful where
  map_injective := fun h => h

instance : (forget K).Full where
  map_surjective f := ⟨f,rfl⟩

end FlatBundle

namespace SimpsonFamily
open PathCover (SimpsonGauges)

variable {K : KahlerBase.{0}} (P : SimpsonFamily K)

abbrev Frames := ∀ X : FlatBundle K, SimpsonGauges (P.reduction X.base) P.sheets

def normalized : P.Frames :=
  fun X => SimpsonGauges.solution (P.reduction X.base) P.sheets

abbrev Endpoint := HiggsGerms.Realized.Endpoint P.sheets P.reduction
  (fun X => (P.reduction X).regular)

variable (U V : P.Frames)

def attach : FlatBundle K ⥤ P.Endpoint where
  obj X := ⟨X.base,(U X).realization⟩
  map f := f

instance : (P.attach U).Faithful where
  map_injective := fun h => h

abbrev realize := HiggsGerms.Realized.realizedFunctor P.sheets P.reduction
  (fun X => (P.reduction X).regular)

def geometric : FlatBundle K ⥤ HiggsMorphisms.Object K.S :=
  P.attach U ⋙ P.realize

instance geometric_faithful : (P.geometric U).Faithful := by
  unfold geometric realize
  infer_instance

theorem geometric_map {X Y : FlatBundle K} (f : X ⟶ Y) (t : X.base.Total) :
    HiggsMorphisms.Hom.map ((P.geometric U).map f) ((U X).gauged.identify t) =
      (U Y).gauged.identify (f.val.onTotal t) :=
  (HiggsGerms.Realized.realized_simpson P.sheets P.reduction
    (fun Z => (P.reduction Z).regular)).2 ((P.attach U).map f) t

theorem geometric_bracket {X Y : FlatBundle K} (f : X ⟶ Y)
    (q : K.Cover) (y : X.base.Y.carrier) :
    HiggsMorphisms.Hom.map ((P.geometric U).map f)
      ((U X).gauged.identify (X.base.bracket q y)) =
        (U Y).gauged.identify (Y.base.bracket q (f.val.ψ y)) :=
  P.geometric_map U f (X.base.bracket q y)

def frameIso : P.attach U ≅ P.attach V where
  hom := { app := fun X => 𝟙 X.base, naturality := fun _ _ _ => rfl }
  inv := { app := fun X => 𝟙 X.base, naturality := fun _ _ _ => rfl }
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

def iso : P.geometric U ≅ P.geometric V :=
  Functor.isoWhiskerRight (P.frameIso U V) P.realize

theorem iso_apply (X : FlatBundle K) (t : X.base.Total) :
    HiggsMorphisms.Hom.map ((P.iso U V).hom.app X) ((U X).gauged.identify t) =
      (V X).gauged.identify t := by
  have ht : (show X.base ⟶ X.base from 𝟙 X.base).val.onTotal t = t :=
    Quot.inductionOn t fun _ => rfl
  have he := (HiggsGerms.Realized.realized_simpson P.sheets P.reduction
    (fun Z => (P.reduction Z).regular)).2 ((P.frameIso U V).hom.app X) t
  exact he.trans (congrArg (V X).gauged.identify ht)

def hodge (K : KahlerBase.{0}) : FlatBundle K ⥤ HiggsMorphisms.Object K.S :=
  (harmonic K).geometric (harmonic K).normalized

/-- No atlas, reduction, or Hamiltonian action is an input. -/
theorem faithful_hodge (K : KahlerBase.{0}) :
    ∃ (F : FlatBundle K ⥤ HiggsMorphisms.Object K.S)
      (e : ∀ X : FlatBundle K, X.base.Total ≃ (F.obj X).total.carrier),
      F.Faithful ∧
      (∀ X t, (F.obj X).projection (e X t) = (X.base.projection t).as) ∧
      ∀ {X Y : FlatBundle K} (f : X ⟶ Y) (t : X.base.Total),
        HiggsMorphisms.Hom.map (F.map f) (e X t) = e Y (f.val.onTotal t) := by
  let P := harmonic K
  exact ⟨P.geometric P.normalized,fun X => (P.normalized X).gauged.identify,
    inferInstance,fun _ _ => rfl,fun f t => P.geometric_map P.normalized f t⟩

end SimpsonFamily
end NonlinearBKNMorphism.Graphs.Suspension
