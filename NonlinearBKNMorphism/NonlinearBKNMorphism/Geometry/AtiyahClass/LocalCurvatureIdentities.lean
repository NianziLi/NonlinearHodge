import NonlinearBKNMorphism.Geometry.AtiyahClass.TangentCurvatureClass
import NonlinearBKNMorphism.Cohomology.KodairaSpencer.TangentConnecting
import NonlinearBKNMorphism.Cohomology.Dolbeault.AnalyticResolution

/-!
# The local square of the two short resolutions

The Leibniz rule with a holomorphic right factor holds for every smooth
coefficient section. On an adapted open, applying it to (∇ − σ) ∘ q and
subtracting from the holomorphic section L − σ ∘ q gives the derivative
of L − ∇ ∘ q on an arbitrary open.
-/

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 12000

noncomputable section
namespace NonlinearHodge.PaperGeometry.Theorem35

open TopologicalSpace CoverDolbeault SplittingCochains TangentSheaves
open DolbeaultExtension
open scoped Manifold

universe u
variable {X S E B V ι I : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι}
variable (P : Presentation (E := E) (B := B) f U V I)
  (seq : TangentConnecting.Sequence (E := E) (B := B) f)

private abbrev coeffForms := verticalForms (E := E) (B := B) (f := f) P.smoothHom

/-- Smoothness and the degree-zero Leibniz rule for a holomorphic right factor. -/
structure PrecompositionFirst : Prop where
  smooth (O : Opens X) (a : Section P.smoothHom O) (q : seq.base.sections O) :
    (fun y : O => (a.val y).comp (q.val y)) ∈ P.smoothHom.regular O
  derivative (O : Opens X) (a : Section (coeffForms P) O) (q : seq.base.sections O)
      (regular : (fun y : O => (a.val y).comp (q.val y)) ∈ (coeffForms P).regular O)
      (x : O) (v : TangentSpace 𝓘(ℂ,E) x.val) :
    ((P.dbar.d0 O ⟨fun y => (a.val y).comp (q.val y), regular⟩).val x) v =
      (((P.dbar.d0 O a).val x) v).comp (q.val x)
/-- The additional rule for precomposition on closed one-forms. -/
structure PrecompositionCalculus : Prop extends PrecompositionFirst P seq where
  closed (O : Opens X) (r : Section P.oneForms O) (hr : P.dbar.d1 O r = 0)
      (q : seq.base.sections O) :
    (fun y : O => -((LinearMap.lcomp ℂ _ (q.val y)).comp (r.val y))) ∈
      AnalyticResolution.closedSections (X := TopCat.of X) P.dbar O

variable (comp : TangentConnecting.RegularPrecomposition P.holHom seq)
  (calcRule : PrecompositionFirst P seq)
  (nabla : P.Connection) (slope : (i : ι) → U.U i → B → V)
  (chartRule : P.frames.Compatible P.dbar)

include comp calcRule in
def middleSection {O : Opens X} (a : seq.ambient.sections O) : Section (coeffForms P) O := by
  let q := seq.projection.hom.app (Opposite.op O) a
  let n := restrict P.smoothHom (show O ≤ ⊤ from le_top)
    (⟨fun x => (nabla.lift x.val).val, nabla.regular⟩ : Section P.smoothHom ⊤)
  refine ⟨fun x => verticalPart (X := TopCat.of X) (p := TangentSequence.projection (E := E) (B := B) f) (fun y => (nabla.lift y).val)
    (fun y => (nabla.lift y).property) x (a.val x), ?_⟩
  have h := (P.smoothHom.regular O).sub_mem (P.holSmooth O ((comp.ambient a.val).2 a.property))
    (calcRule.smooth O n q)
  exact h

include comp calcRule in
/-- The coordinate Leibniz rule identifies the derivative of the vertical
correction with minus curvature precomposed by the projected section. -/
theorem middleSection_dbar (O : Opens X) (a : seq.ambient.sections O) (x : O) :
    (P.dbar.d0 O (middleSection P seq comp calcRule nabla a)).val x =
      signedCurvature (X := TopCat.of X) (p := TangentSequence.projection (E := E) (B := B) f)
        (fun y => (P.curvatureForm nabla slope chartRule).val.val ⟨y, trivial⟩)
        x.val ((seq.projection.hom.app (Opposite.op O) a).val x) := by
  let m := middleSection P seq comp calcRule nabla a
  let q := seq.projection.hom.app (Opposite.op O) a
  let r := P.curvatureForm nabla slope chartRule
  change (P.dbar.d0 O m).val x = signedCurvature (X := TopCat.of X) (p := TangentSequence.projection (E := E) (B := B) f) (fun y => r.val.val ⟨y, trivial⟩) x.val (q.val x)
  obtain ⟨i, hi⟩ := U.covers x.val
  let J := O ⊓ U.U i
  let l : J ≤ O := inf_le_left
  let j : J ≤ U.U i := inf_le_right
  let y : J := ⟨x.val, x.property, hi⟩
  let qi := seq.base.presheaf.map (CategoryTheory.homOfLE l).op q
  let corr := correction P.holSmooth P.sigma nabla i
  let t := restrict (coeffForms P) j corr
  let tq : Section (coeffForms P) J :=
    ⟨fun z => (t.val z).comp (qi.val z),
     calcRule.smooth J ⟨toAmbient (E := E) (B := B) (f := f) J t.val, t.property⟩ qi⟩
  let mi := restrict (coeffForms P) l m
  have hh : toAmbient (E := E) (B := B) (f := f) J (mi + tq).val ∈ P.holHom.regular J := by
    let ai := seq.ambient.presheaf.map (CategoryTheory.homOfLE l).op a
    let si := restrict P.holHom j (⟨fun z => (P.sigma.lift i z).val, P.sigma.regular i⟩ :
      Section P.holHom (U.U i))
    have hh' := (P.holHom.regular J).sub_mem ((comp.ambient ai.val).2 ai.property)
      ((comp.ambient _).2 (comp.precomp J ⟨si.val, (comp.ambient si.val).1 si.property⟩ qi))
    convert hh' using 1
    funext z
    apply LinearMap.ext
    intro b
    change (a.val ⟨z.val,l z.property⟩ b - (nabla.lift z.val).val (qi.val z b)) +
          ((nabla.lift z.val).val (qi.val z b) - (P.sigma.lift i ⟨z.val,j z.property⟩).val (qi.val z b)) =
      a.val ⟨z.val,l z.property⟩ b - (P.sigma.lift i ⟨z.val,j z.property⟩).val (qi.val z b)
    abel
  have dz := P.holKernel J (mi + tq) hh
  rw [map_add] at dz
  have dm : P.dbar.d0 J mi = -(P.dbar.d0 J tq) := eq_neg_of_add_eq_zero_left dz
  have hr : (P.dbar.d0 J t).val y = r.val.val ⟨x.val, trivial⟩ := by
    have hr' := P.frames.local_eq_of_represents chartRule (P.curvatureForm_spec nabla slope chartRule)
      i (⟨x.val,hi⟩ : U.U i)
    have res := congrArg (fun v : Section P.oneForms J => v.val y) (P.dbar.restrict_d0 j corr)
    exact res.symm.trans hr'
  have res := congrArg (fun v : Section P.oneForms J => v.val y) (P.dbar.restrict_d0 l m)
  change (P.dbar.d0 O m).val x = (P.dbar.d0 J mi).val y at res
  rw [res, dm]
  apply LinearMap.ext
  intro v
  have prodRule := calcRule.derivative J t qi tq.property y v
  rw [hr] at prodRule
  exact congrArg Neg.neg prodRule


variable (inputs : AnalyticResolution.Inputs P.dbar seq)

include comp in
/-- All three squares/regularity conditions for the given smooth splitting
follow from universal precomposition rules. -/
theorem localRules_of_precomposition (rules : PrecompositionCalculus P seq) :
    LocalRules inputs.resolution (fun x => (nabla.lift x).val) (fun x => (nabla.lift x).property)
      (fun x => (P.curvatureForm nabla slope chartRule).val.val ⟨x, trivial⟩) where
  middleRegular := fun a ha => (middleSection P seq comp rules.toPrecompositionFirst nabla ⟨a, ha⟩).property
  rightRegular := by
    intro O a ha
    let r := P.curvatureForm nabla slope chartRule
    let h : O ≤ ⊤ := le_top
    let rO := restrict P.oneForms h r.val
    have closed : P.dbar.d1 O rO = 0 := by
      rw [← P.dbar.restrict_d1 h r.val, r.property, map_zero]
    exact rules.closed O rO closed ⟨a, ha⟩
  localDerivative a x := middleSection_dbar P seq comp rules.toPrecompositionFirst nabla slope chartRule _ a x

end NonlinearHodge.PaperGeometry.Theorem35
