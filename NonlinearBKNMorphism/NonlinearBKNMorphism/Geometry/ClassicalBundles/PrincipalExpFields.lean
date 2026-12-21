import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalExpVelocity

/-!
# Principal horizontal lifts and Higgs fields in exponential coordinates

The signed right-invariant field lifts the base direction and is killed
by the principal form. Its type components give the actual horizontal
coefficients. The invariant Higgs field has the opposite sign convention.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

variable (Ω : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

local notation "expSec" => exponentialSection D s i

def expHorizontal (v : S.model) (z : G.model) : G.model :=
  invariant (exponentialFrame D) (-sectionForm D Ω s i v) z

theorem expHorizontal_lift (v : S.model) :
    ∀ᶠ z in 𝓝 (0 : G.model),
      let u := mfderiv L J expSec (s,z) (v,expHorizontal D Ω s i v z)
      mfderiv J B D.proj ((expSec) (s,z)) u = v ∧ Ω.omega ((expSec) (s,z)) u = 0 := by
  let a := -sectionForm D Ω s i v
  have ha : Ω.omega (i.sec s) (chartVelocity D s i v a) = 0 :=
    (horizontal_iff D Ω s i v a).mpr rfl
  filter_upwards [translated_velocity D s i v a] with z hz
  let g := (exponential D).e z
  constructor
  · exact (congrArg (mfderiv J B D.proj (D.right (i.sec s) g)) hz).trans
      ((right_projection D (i.sec s) g (chartVelocity D s i v a)).trans
        (projection_velocity D s i v a))
  · refine (congrArg (Ω.omega (D.right (i.sec s) g)) hz).trans
      ((Ω.equivariant _ _ _).trans ?_)
    rw [ha]
    exact map_zero _

theorem expHorizontal_type (t : Bool) (v : S.model) :
    (fun z => splitC t (expHorizontal D Ω s i v z)
      (expHorizontal D Ω s i (Complex.I • v) z)) =ᶠ[𝓝 0] expCoefficient D Ω s i t v := by
  refine Filter.EventuallyEq.trans ?_ (expCoefficient_germ D Ω s i t v).symm
  rw [horizontal_eq]
  filter_upwards with z
  let M := (fderiv ℂ (exponentialFrame D).mul (0,z)).comp
    (ContinuousLinearMap.inl ℂ G.model G.model)
  change splitC t (M (-sectionForm D Ω s i v)) (M (-sectionForm D Ω s i (Complex.I • v))) =
    -(M (formCoefficient D Ω s i t v))
  rw [map_neg,map_neg]
  exact splitC_map (-M.toLinearMap) t _ _

def higgsInFrame (T : InvariantHiggs D) (v : S.model) : G.model :=
  adEval D (based D s i) (toAdForm D T s v)

theorem field_in_frame (T : InvariantHiggs D) (v : S.model) :
    fundamentalEquiv D (i.sec s) (higgsInFrame D s i T v) = T.field (i.sec s) v := by
  unfold higgsInFrame
  rw [← qP_field D T (based D s i)]
  unfold qP
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact (fundamentalEquiv D (i.sec s)).apply_symm_apply _

theorem expHiggs_field (T : InvariantHiggs D) (v : S.model) :
    ∀ᶠ z in 𝓝 (0 : G.model),
      mfderiv L J expSec (s,z) (0,expHiggs D s i (higgsInFrame D s i T v) z) =
        (T.field ((expSec) (s,z)) v).val := by
  let a := higgsInFrame D s i T v
  have ha : (show E from chartVelocity D s i 0 a) = (T.field (i.sec s) v).val :=
    (exponentialSection_velocity D s i 0 a).symm.trans
      ((exponential_vertical D s i a).trans (congrArg Subtype.val (field_in_frame D s i T v)))
  filter_upwards [translated_velocity D s i 0 a,expHiggs_germ D s i a] with z hz he
  let g := (exponential D).e z
  exact (congrArg (fun b => mfderiv L J expSec (s,z) (0,b)) he).trans
    (hz.trans ((congrArg (mfderiv J J (fun p => D.right p g) (i.sec s)) ha).trans
      (T.invariant (i.sec s) g v)))

end NonlinearBKNMorphism.ClassicalBundles.Principal
