import ComplexFiberBundle.Topology.Surfaces.CollarOrientation
import ComplexFiberBundle.Topology.Surfaces.PolygonSeamChart

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) ⊤ S]
  {n : ℕ}

namespace SignedPolygon

/-- Opposite signs mean that each pair is traversed in reverse directions
in the positively ordered boundary. -/
def OppositeSigns (w : SignedPolygon n) : Prop := ∀ i, w.sign i ≠ w.sign (w.mate i)

theorem opposite_of_realization (w : SignedPolygon n) (e : w.realization ≃ₜ S) :
    w.OppositeSigns := by
  intro i he
  obtain ⟨H,θ,φ,hH,hinj,hθ,hφ,hm,hn,ht,hb⟩ := w.strip_seam i he
  have h₁ : ContinuousOn (e ∘ w.project) (ball (0:ℂ) 1) :=
    e.continuous.comp_continuousOn w.inside.1
  have h₂ : InjOn (e ∘ w.project) (ball (0:ℂ) 1) :=
    fun _ ha _ hb he => w.inside.2 ha hb (e.injective he)
  have h₃ : ContinuousOn (e ∘ H) verticalBand := e.continuous.comp_continuousOn hH
  have h₄ : InjOn (e ∘ H) verticalBand := fun _ ha _ hb he => hinj ha hb (e.injective he)
  exact no_positive_collar_pair h₁ h₂ h₃ h₄ hθ hφ hm hn
    (fun z hz hu => congrArg e (ht z hz hu))
    (fun z hz hl => congrArg e (hb z hz hl))

/-- The standard edge identifications are a point of arc i with the
point of complementary parameter on its mate. -/
def reverseStep (w : SignedPolygon n) (x y : RoundDisk) : Prop :=
  ∃ i t, w.arc i t = x ∧ w.arc (w.mate i) (σ t) = y

abbrev reverseSurface (w : SignedPolygon n) := Quotient (Relation.EqvGen.setoid w.reverseStep)

theorem reverse_eq {w : SignedPolygon n} (h : w.OppositeSigns) :
    w.wordStep = w.reverseStep := by
  funext x y
  apply propext
  rw [w.wordStep_iff]
  simp only [reverseStep,ite_eq_right (h _)]

theorem reverse_realization (w : SignedPolygon n) (e : w.realization ≃ₜ S) :
    Nonempty (w.reverseSurface ≃ₜ S) := by
  have h := reverse_eq (w.opposite_of_realization e)
  unfold reverseSurface
  rw [← h]
  exact ⟨e⟩

end SignedPolygon

theorem compactSurfaceOppositePairs [T2Space S] [ConnectedSpace S] [CompactSpace S] :
    ∃ n : ℕ, ∃ w : SignedPolygon n, w.OppositeSigns ∧ Nonempty (w.reverseSurface ≃ₜ S) := by
  obtain ⟨n,w,⟨e⟩⟩ := compactSurfacePolygon (S := S)
  exact ⟨n,w,w.opposite_of_realization e,w.reverse_realization e⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
