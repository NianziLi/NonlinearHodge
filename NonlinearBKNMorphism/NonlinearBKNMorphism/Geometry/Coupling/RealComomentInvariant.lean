import NonlinearBKNMorphism.Geometry.Coupling.RealFiberInvariant
import NonlinearBKNMorphism.Geometry.Coupling.UniqueMoment

/-!
# Independence of the normalized comoment from the fiber parameters

A smooth change of parameters pulls back the contraction one-form and
preserves the mean. Thus the domain of Hamiltonians and the normalized
primitive, viewed on the actual fiber, are intrinsic.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.SymplecticSlice

open MeasureTheory
open scoped Manifold ContDiff

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [T2Space X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [CompactSpace Y] {f : X → S} {s : S} {W : Subfibrations.TwoForm (B × V) X}

local notation "IY" => 𝓘(ℝ,V)
local notation "IX" => 𝓘(ℝ,B × V)

section Fiber

variable (F G : SymplecticSlice V Y f s W)

/-- The negative contraction is a covector under a change of fiber parameters. -/
theorem contraction_change (ξ : {x : X // f x = s} → B × V) (y : Y) (v : V) :
    G.contraction ξ (F.change G y) (D V V (F.change G) y v) = F.contraction ξ y v := by
  have he : G.incl ∘ F.change G = F.incl := funext (F.incl_change G)
  have hd := mfderiv_comp y
    (show MDifferentiableAt IY IX G.incl (F.change G y) from
      (G.smooth _).mdifferentiableAt (by simp))
    ((F.change_smooth G y).mdifferentiableAt (by simp))
  rw [he] at hd
  have hD : D V (B × V) G.incl (F.change G y) (D V V (F.change G) y v) =
      D V (B × V) F.incl y v := DFunLike.congr_fun hd.symm v
  have hG : G.e (F.change G y) = F.e y := G.e.apply_symm_apply _
  rw [contraction_eval, contraction_eval, hD, hG, F.incl_change]

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

/-- A normalized primitive remains normalized after pullback. -/
theorem primitive_change {ξ : {x : X // f x = s} → B × V} {h : Y → ℝ}
    (hh : IsNormalizedPrimitive G.measure (G.contraction ξ) h) :
    IsNormalizedPrimitive F.measure (F.contraction ξ) (h ∘ F.change G) := by
  have hd := (F.change_smooth G).mdifferentiable (by simp)
  have hm := (F.change G).continuous.measurable
  refine ⟨hh.differentiable.comp hd, ?_, ?_, ?_⟩
  · intro y
    rw [mfderiv_comp y (hh.differentiable _) (hd y), hh.differential]
    exact ContinuousLinearMap.ext (F.contraction_change G ξ y)
  · have hI : Integrable h (Measure.map (F.change G) F.measure) := by
      rw [F.map_change G]
      exact hh.integrable
    exact hI.comp_measurable hm
  · have hI := integral_map (μ := F.measure) hm.aemeasurable
      hh.differentiable.continuous.aestronglyMeasurable
    rw [F.map_change G] at hI
    exact hI.symm.trans hh.zero

variable [TopologicalSpace S] [ChartedSpace B S]

private theorem hamiltonians_le : G.hamiltonians ≤ F.hamiltonians := by
  rintro ξ ⟨hξ,h,hh⟩
  exact ⟨hξ, _, F.primitive_change G hh⟩

/-- The domain in the space of fields on the level set is unchanged. -/
theorem hamiltonians_eq : F.hamiltonians = G.hamiltonians :=
  le_antisymm (G.hamiltonians_le F) (F.hamiltonians_le G)

end Fiber

variable [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (F G : ∀ t, SymplecticSlice V Y f t W)

private theorem normalized_change (M : FiberComoment B V f) (h : Normalized G M) :
    Normalized F M := by
  refine ⟨h.1.trans (funext fun t => (G t).hamiltonians_eq (F t)), ?_⟩
  intro t A hA
  have hp := (F t).primitive_change (G t) (h.2 t A hA)
  have he : (G t).incl ∘ (F t).change (G t) = (F t).incl :=
    funext ((F t).incl_change (G t))
  rw [Function.comp_assoc, he] at hp
  exact hp

/-- The normalization condition does not depend on the family of parameters. -/
theorem normalized_iff (M : FiberComoment B V f) : Normalized F M ↔ Normalized G M :=
  ⟨normalized_change G F M, normalized_change F G M⟩

/-- The normalized comoment is independent of the choices made on the fibers. -/
theorem comoment_eq [ConnectedSpace Y] : comoment F = comoment G :=
  Normalized.unique G ((normalized_iff F G _).mp (normalized_comoment F))

end NonlinearBKNMorphism.Coupling.Global.SymplecticSlice
