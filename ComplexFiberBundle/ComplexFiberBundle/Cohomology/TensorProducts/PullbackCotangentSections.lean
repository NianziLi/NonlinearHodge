import ComplexFiberBundle.Cohomology.TensorProducts.BaseProjectionFormula
import ComplexFiberBundle.Cohomology.TensorProducts.IntrinsicTensorSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Pulling holomorphic cotangent sections from the base to the total space

A common holomorphic frame cover supplies frames on S whose pullbacks are
holomorphic in the adapted atlas on X. The pullback of a base covector is
then the covector in the same fiber over each point of X. The adjunction
of sheaves of modules supplies the comparison with the categorical pullback.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas.CotangentPullback

open CoverDolbeault HolomorphicFrames BaseTangentFrame BaseTangentFrame.HolomorphicOnBase

universe u
variable {X S E B V ι κ : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)
  {T : OpenCover S κ}
  {A : Frames (X := TopCat.of S) T (fun s => TangentSpace 𝓘(ℂ,B) s) B}

local instance mapSiteContinuous :
    Functor.IsContinuous.{u} (Opens.map (frameBaseMap k))
      (Opens.grothendieckTopology (TopCat.of S)) (Opens.grothendieckTopology (TopCat.of X)) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map (frameBaseMap k))
    (coverPreserving_opens_map (frameBaseMap k))

local notation "pre" => framePreimage k
local notation "Ω" => regularSections (E := B) (dualFrames A)

/-- Inverse image of a holomorphic scalar function is holomorphic. -/
def scalarPull (O : Opens S) :
    holomorphicScalars B O →+* holomorphicScalars E (pre O) where
  toFun a := ⟨fun x => a.val ⟨f x.val,x.property⟩, by
    intro x
    obtain ⟨g,hg,J,hJ,h,he⟩ := a.property ⟨f x.val,x.property⟩
    exact ⟨g ∘ f,hg.comp x.val (k.holomorphic x.val),pre J,hJ,fun _ hx => h hx,
      fun y => he ⟨f y.val,y.property⟩⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The morphism on holomorphic structure sheaves induced by f. -/
def scalarMap : scalarRingSheaf B (TopCat.of S) ⟶
    ((Opens.map (frameBaseMap k)).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (TopCat.of S)) (Opens.grothendieckTopology (TopCat.of X))).obj
        (scalarRingSheaf E (TopCat.of X)) where
  hom := { app := fun O => RingCat.ofHom (scalarPull k O.unop)
           naturality := fun _ _ _ => rfl }

variable {k} {O : Opens S} {n : ℕ} {b : BaseTangentFrame k O n}

private def evalCovector (y : pre O) (w : TangentSpace 𝓘(ℂ,B) (f y.val)) :
    k.pulledCotangent.sections (pre O) →+ ℂ where
  toFun a := a.val y w
  map_add' _ _ := rfl
  map_zero' := rfl

private def rowSummand (H : HolomorphicOnBase b A) (q : (Ω).sections O) (i : Fin n) :
    k.pulledCotangent.sections (pre O) :=
  ⟨fun x => (H.cotangentCoordinates q i).val ⟨f x.val,x.property⟩ • (b.basis ⟨f x.val,x.property⟩).coord i,
    regular_smul_pull (frameBaseMap k) (dualFrames k.baseFrame) k.holomorphic
      (H.cotangentCoordinates q i) (s := fun x : pre O => (b.basis ⟨f x.val,x.property⟩).coord i)
      (b.rows i)⟩

private theorem regular_in_frame (H : HolomorphicOnBase b A) (q : (Ω).sections O) :
    k.pulledCotangent.pred (U := pre O) (fun x => q.val ⟨f x.val,x.property⟩) := by
  let t : k.pulledCotangent.sections (pre O) := ∑ i, rowSummand H q i
  have e : t.val = (fun x : pre O => q.val ⟨f x.val,x.property⟩) := by
    funext y
    apply LinearMap.ext
    intro w
    change evalCovector y w (∑ i, rowSummand H q i) = _
    rw [map_sum]
    let s : O := ⟨f y.val,y.property⟩
    change (∑ i, q.val s (b.basis s i) * (b.basis s).repr w i) = q.val s w
    calc
      _ = ∑ i, (b.basis s).repr w i • q.val s (b.basis s i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      _ = q.val s w := by simp only [← map_smul, ← map_sum, Module.Basis.sum_repr]
  exact e ▸ t.property

variable {J : Type u} (D : TangentFrameCover A k J)

/-- On any base open, the fiberwise pullback is a holomorphic section of k.pulledCotangent. -/
def pullSection (O : Opens S) (q : (Ω).sections O) : k.pulledCotangent.sections (pre O) := by
  let a (x : pre O) := q.val ⟨f x.val,x.property⟩
  refine ⟨a,k.pulledCotangent.locality a ?_⟩
  intro x
  obtain ⟨j,hj⟩ := D.cover.covers (f x.val)
  let W := O ⊓ D.cover.U j
  let hO : W ≤ O := inf_le_left
  let hD : W ≤ D.cover.U j := inf_le_right
  let hX : pre W ≤ pre O := fun _ hy => hO hy
  exact ⟨pre W,⟨x.property,hj⟩,homOfLE hX,regular_in_frame ((D.regular j).restrict hD)
    ((Ω).presheaf.map (homOfLE hO).op q)⟩

@[simp] theorem pullSection_apply (O : Opens S) (q : (Ω).sections O) (x : pre O) :
    (pullSection D O q).val x = q.val ⟨f x.val,x.property⟩ := rfl

/-- The coordinate-free formula commutes with restriction to every smaller open. -/
theorem pullSection_restrict (O W : Opens S) (h : W ≤ O) (q : (Ω).sections O) :
    k.pulledCotangent.presheaf.map (homOfLE (show pre W ≤ pre O from fun _ hx => h hx)).op
      (pullSection D O q) = pullSection D W ((Ω).presheaf.map (homOfLE h).op q) := rfl

/-- Pullback on sections gives a morphism over the sheaf of holomorphic functions on S. -/
def toPushforward : cotangentModuleSheaf A ⟶
    (SheafOfModules.pushforward.{u} (J := Opens.grothendieckTopology (TopCat.of S)) (K := Opens.grothendieckTopology (TopCat.of X)) (F := Opens.map (frameBaseMap k)) (scalarMap k)).obj k.pulledCotangentModuleSheaf where
  val := {
    app := fun O => ModuleCat.homEquiv.symm {
      toFun := pullSection D O.unop
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    naturality := fun _ => rfl }

/-- The adjoint comparison from mathlib's categorical pullback of the base cotangent sheaf. -/
def fromCategoricalPullback [(SheafOfModules.pushforward.{u} (J := Opens.grothendieckTopology (TopCat.of S)) (K := Opens.grothendieckTopology (TopCat.of X)) (F := Opens.map (frameBaseMap k)) (scalarMap k)).IsRightAdjoint] :
    (SheafOfModules.pullback.{u} (J := Opens.grothendieckTopology (TopCat.of S)) (K := Opens.grothendieckTopology (TopCat.of X)) (F := Opens.map (frameBaseMap k)) (scalarMap k)).obj (cotangentModuleSheaf A) ⟶
      k.pulledCotangentModuleSheaf :=
  ((SheafOfModules.pullbackPushforwardAdjunction.{u} (J := Opens.grothendieckTopology (TopCat.of S)) (K := Opens.grothendieckTopology (TopCat.of X)) (F := Opens.map (frameBaseMap k)) (scalarMap k)).homEquiv _ _).symm
    (toPushforward D)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas.CotangentPullback
