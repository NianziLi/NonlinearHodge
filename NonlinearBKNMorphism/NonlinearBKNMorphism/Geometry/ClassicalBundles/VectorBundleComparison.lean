import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorNativeDerivative
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorPseudo
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorChern

/-!
# The vector bundle comparisons on dependent fibers

The section and its real derivative are taken in the original bundle.
The values in the actual fibers are related to the vertical tangent
kernel by complex linear equivalences. The connection and Higgs data
are given in the frames of that bundle.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Native

set_option maxHeartbeats 650000

universe u
variable (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (E : S → Type*) [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)]
  [∀ s, Module ℝ (E s)] [∀ s, TopologicalSpace (E s)]
  [TopologicalSpace (TotalSpace V E)] [FiberBundle V E]
  [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,B)]

variable [NormedSpace ℂ B]

local notation "A" => atlas B V E

/-- The canonical fiber identification for the given vector bundle. -/
def iota (u : ∀ t, E t) (s : S) : E s ≃ₗ[ℂ] (A).Vertical s (components V E u s) :=
  (VectorBundle.continuousLinearEquivAt ℂ V E s).toLinearEquiv.trans
    ((A).iota s (components V E u s))

theorem mem_vertical (u : ∀ t, E t) (s : S) (z : B × V) :
    z ∈ (A).Vertical s (components V E u s) ↔
      projection B V E (TotalSpace.mk' V s (u s)) z = 0 := by
  rw [projection_eq]
  rfl

theorem iota_line (u : ∀ t, E t) (s : S) (w : E s) :
    HasDerivAt (fun t : ℂ => (trivializationAt V E s
      (TotalSpace.mk' V s (u s + t • w))).2) (iota B V E u s w).val.2 0 := by
  let e := VectorBundle.continuousLinearEquivAt ℂ V E s
  change HasDerivAt (fun t : ℂ => e (u s + t • w)) (e w) 0
  simp only [map_add,map_smul]
  simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).smul_const (e w)).const_add (e (u s))

variable (D : (atlas B V E).Connection) (T : (atlas B V E).Higgs)
  (u W : ∀ t, E t)

local notation "U" => components V E u
local notation "R" => components V E W

/-- The covariant derivative as an element of the original fiber. -/
def covariant (s : S) (v : B) : E s :=
  (VectorBundle.continuousLinearEquivAt ℂ V E s).symm (D.covariant U s v)

theorem covariant_eq [IsManifold 𝓘(ℝ,B) ∞ S]
    (hu : ContMDiff 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V)) ∞ (fun t => TotalSpace.mk' V t (u t)))
    (s : S) (v : B) :
    sectionD B V E u s v - D.horizontal s (U s) v =
      (iota B V E u s (covariant B V E D u s v)).val := by
  rw [sectionD_eq B V E u hu]
  refine (D.covariant_eq ((smooth_iff B V E u).mpr hu) s v).trans ?_
  simp only [iota,covariant,LinearEquiv.trans_apply,ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply]

theorem pullback_eq (p : Bool) (s : S) (v : B) :
    (iota B V E u s).symm
      (D.pullback p U (fun t => iota B V E u t (W t)) s v) =
        (VectorBundle.continuousLinearEquivAt ℂ V E s).symm (D.deriv p R s v) := by
  change (iota B V E u s).symm (D.pullback p U ((A).alongEquiv U R) s v) = _
  rw [D.pullback_eq]
  exact congrArg (VectorBundle.continuousLinearEquivAt ℂ V E s).symm
    (((A).iota s (U s)).symm_apply_apply _)

theorem curvature_eq (s : S) (v w : B) :
    (iota B V E u s).symm (D.pulledTotal U s v w) =
      -((VectorBundle.continuousLinearEquivAt ℂ V E s).symm (D.totalCurv s v w (U s))) := by
  rw [← map_neg]
  exact congrArg (VectorBundle.continuousLinearEquivAt ℂ V E s).symm
    (D.pulledTotal_eq U s v w)

theorem higgs_eq (s : S) (v : B) :
    (iota B V E u s).symm (T.nonlinear s v (U s)) =
      -((VectorBundle.continuousLinearEquivAt ℂ V E s).symm (T.action s v (U s))) := by
  rw [← map_neg]
  exact congrArg (VectorBundle.continuousLinearEquivAt ℂ V E s).symm (T.along_eq U s v)

theorem higgs_section_iff [IsManifold 𝓘(ℝ,B) ∞ S]
    (hu : ContMDiff 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V)) ∞ (fun t => TotalSpace.mk' V t (u t))) :
    (∀ s v, D.nonlinear false U s v = 0 ∧ T.nonlinear s v (U s) = 0) ↔
      (∀ s v, (VectorBundle.continuousLinearEquivAt ℂ V E s).symm
          (D.deriv false U s v) = 0 ∧
        (VectorBundle.continuousLinearEquivAt ℂ V E s).symm (T.action s v (U s)) = 0) := by
  rw [T.higgsSection_iff D ((smooth_iff B V E u).mpr hu)]
  have h (s : S) (z : V) :
      (VectorBundle.continuousLinearEquivAt ℂ V E s).symm z = 0 ↔ z = 0 := by
    let e := (VectorBundle.continuousLinearEquivAt ℂ V E s).symm
    exact ⟨fun hz => e.injective (hz.trans (map_zero e).symm),fun hz => by rw [hz,map_zero]⟩
  simp only [h]

theorem linearized_eq (s : S) (v : B) (z : E s) :
    (iota B V E u s).symm (T.linearized U s v (iota B V E u s z)) =
      -((VectorBundle.continuousLinearEquivAt ℂ V E s).symm
        (T.action s v (VectorBundle.continuousLinearEquivAt ℂ V E s z))) := by
  let e := VectorBundle.continuousLinearEquivAt ℂ V E s
  change e.symm (((A).iota s (U s)).symm
    (T.linearized U s v ((A).iota s (U s) (e z)))) = _
  rw [T.linearized_apply,LinearEquiv.symm_apply_apply,map_neg]

theorem pseudo_eq (s : S) (v w : B) :
    (iota B V E u s).symm (T.pulledPseudo D U s v w) =
      -((VectorBundle.continuousLinearEquivAt ℂ V E s).symm (T.pseudo D s v w (U s))) := by
  rw [← map_neg]
  exact congrArg (VectorBundle.continuousLinearEquivAt ℂ V E s).symm
    (T.pulledPseudo_eq D U s v w)

end Native
end NonlinearBKNMorphism.ClassicalBundles.Vector
