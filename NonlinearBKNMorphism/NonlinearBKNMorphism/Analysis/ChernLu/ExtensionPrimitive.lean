import NonlinearBKNMorphism.Analysis.ChernLu.ExtensionClass

/-!
# Exactness and splitting of the holomorphic tangent sequence

An exact representative has a single global vertical primitive. Removing
that primitive from the original smooth horizontal lift gives a holomorphic
splitting. Conversely the difference with any holomorphic splitting is a
primitive in every adapted chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Dolbeault NonlinearHodge.PaperGeometry
open scoped ContDiff Topology Manifold

universe u
set_option maxHeartbeats 350000

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {H K : X → E →L[ℂ] W}

def Primitive (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : X → M) (H K : X → E →L[ℂ] W) : Prop :=
  (∀ t v, df (E := E) (W := W) f t (K t v) = 0) ∧
  OnProducts W f (liftTest (V := V) K) ∧
  ∀ (p : M) (a : OpenPartialHomeomorph X (E × V)), Adapted W f p a →
    ∀ z ∈ a.target, ∀ r, extensionForm H p a z r = barD (coordinates K p a) z r

theorem Primitive.correct (h : Primitive V f H K) (hL : Split f H)
    (hH : OnProducts W f (liftTest (V := V) H)) :
    Split f (H-K) ∧ OnProducts W f (holTest (V := V) (H-K)) := by
  constructor
  · intro t v
    change df (E := E) (W := W) f t (H t v - K t v) = v
    rw [map_sub,hL,h.1,sub_zero]
  intro p a ha hp z hz
  have A : Adapted W f p a := ⟨ha,hp⟩
  have hdiff := ((A.smooth hH hz).sub (A.smooth h.2.1 hz)).differentiableAt (by simp)
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_of_barD_eq_zero
  · rw [coordinates_sub]
    exact hdiff
  intro r
  rw [← A.difference hH h.2.1 hz, h.2.2 p a A z hz r]
  exact sub_self _

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]

theorem primitive_of_holomorphic (hL : Split f H) (hH : OnProducts W f (liftTest (V := V) H))
    (hK : Split f K) (hk : OnProducts W f (holTest (V := V) K)) :
    Primitive V f H (H-K) := by
  refine ⟨difference_vertical hL hK,?_,?_⟩
  · intro p a ha hp
    let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    have hs := (MultiComplexRegularity.differentiableOn_contDiffOn_complex
      a.open_target (hk p a ha hp)).restrict_scalars ℝ
    unfold liftTest
    rw [coordinates_sub]
    exact (hH p a ha hp).sub hs
  intro p a A z hz r
  have hd := (A.test hk).differentiableAt (a.open_target.mem_nhds hz)
  rw [coordinates_sub,barD_sub ((A.smooth hH hz).differentiableAt (by simp))
    (hd.restrictScalars ℝ),barD_eq_zero_of_differentiableAt hd,sub_zero]
  rfl

theorem exact_iff_holomorphic_split (hL : Split f H) (hH : OnProducts W f (liftTest (V := V) H)) :
    (∃ K, Primitive V f H K) ↔
      ∃ K : X → E →L[ℂ] W, Split f K ∧ OnProducts W f (holTest (V := V) K) := by
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨H-K,hK.correct hL hH⟩
  rintro ⟨K,hK,hk⟩
  exact ⟨H-K,primitive_of_holomorphic hL hH hK hk⟩

end NonlinearBKNMorphism.ChernLu.HomChart
