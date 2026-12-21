import NonlinearBKNMorphism.Geometry.HodgeVariation.TransitionIsotopyAlongPaths
import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedCurveIsomorphismRigidity

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

namespace LocalMarking

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {B S E : Type*} [TopologicalSpace B] [ChartedSpace V B]
  [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace E] [ChartedSpace W E]
  [IsManifold 𝓘(ℝ, V) ∞ B] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [IsManifold 𝓘(ℝ, W) ∞ E]
  {q : E → B} {o : SurfaceOrientation S} {P : E → Set (W × W)}

/-- Smoothness of the projection follows from the inverse product chart. -/
theorem projection (F : SurfaceTrivialization V W q o P) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ q := by
  have h : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ (fun y => (F.e.symm y).1) :=
    contMDiff_fst.comp F.inverse_smooth
  apply h.congr
  intro y
  simpa only [F.e.apply_symm_apply] using F.over_base (F.e.symm y)

variable (F : SurfaceTrivialization V W q o P) (A : Opens B)

def totalOpen : Opens E := ⟨q ⁻¹' (A : Set B), A.isOpen.preimage (projection F).continuous⟩

def restriction : totalOpen F A → A := fun y => ⟨q y.val,y.property⟩

def frames (y : totalOpen F A) := P y.val

def product : (A × S) ≃ totalOpen F A where
  toFun z := ⟨F.e (z.1.val,z.2),show q (F.e (z.1.val,z.2)) ∈ A by
    rw [F.over_base]; exact z.1.property⟩
  invFun y := (restriction F A y,(F.e.symm y.val).2)
  left_inv z := by
    apply Prod.ext
    · exact Subtype.ext (F.over_base _)
    · exact congrArg (fun w : B × S => w.2) (F.e.symm_apply_apply (z.1.val,z.2))
  right_inv y := by
    apply Subtype.ext
    change F.e (q y.val,(F.e.symm y.val).2) = y.val
    have h := F.over_base (F.e.symm y.val)
    rw [F.e.apply_symm_apply] at h
    rw [h,Prod.mk.eta,F.e.apply_symm_apply]

/-- Restrict both the total space and base to an arbitrary open set.
The orientations use exactly the old chart columns on the open subtype. -/
def restrict : SurfaceTrivialization V W (restriction F A) o (frames F A) where
  e := product F A
  over_base z := Subtype.ext (F.over_base _)
  smooth := by
    apply (ContMDiff.subtypeVal_comp_iff (totalOpen F A) _).mp
    have h₁ : ContMDiff ((𝓘(ℝ, V)).prod (𝓘(ℝ, Plane))) 𝓘(ℝ, V) ∞
        (fun z : A × S => z.1.val) :=
      (contMDiff_subtype_val (U := A)).comp contMDiff_fst
    exact F.smooth.comp (h₁.prodMk contMDiff_snd)
  inverse_smooth := by
    have h₁ : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ (restriction F A) := by
      apply (ContMDiff.subtypeVal_comp_iff A _).mp
      exact (projection F).comp contMDiff_subtype_val
    have h₂ : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Plane) ∞
        (fun y : totalOpen F A => (F.e.symm y.val).2) :=
      contMDiff_snd.comp (F.inverse_smooth.comp contMDiff_subtype_val)
    exact h₁.prodMk h₂
  preserves b p hp := F.preserves b.val p hp

def marking (b : B) : S ≃ₜ {y : E // q y = b} where
  toEquiv := onFiber F b
  continuous_toFun :=
    (F.smooth.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun :=
    continuous_snd.comp (F.inverse_smooth.continuous.comp continuous_subtype_val)

theorem marking_apply (b : B) (s : S) : (marking F b s).val = F.e (b,s) := rfl

theorem restrict_apply (b : A) (s : S) :
    ((restrict F A).e (b,s)).val = F.e (b.val,s) := rfl

/-- Every local product chart computes a locally constant transition
class for the original trivialization. -/
theorem localMarking [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (G : SurfaceTrivialization V W (restriction F A) o (frames F A)) (b : A) :
    ∀ᶠ c in 𝓝 b,
      SmoothlyIsotopic o (transitionDiffeo (restrict F A) G b) (transitionDiffeo (restrict F A) G c) ∧
      isotopyClass o (transitionDiffeo (restrict F A) G b) =
      isotopyClass o (transitionDiffeo (restrict F A) G c) :=
  (transitionIsotopyAlongPaths _ _ (projection (restrict F A))).2 b

end LocalMarking
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
