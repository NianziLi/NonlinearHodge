import NonlinearBKNMorphism.Geometry.HodgeVariation.TransitionIsotopyAlongPaths
import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedCurveIsomorphismRigidity

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

namespace MarkedMaps

variable {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

def unitMark (o : SurfaceOrientation S) : DirectDiffeo o where
  e := Equiv.refl _
  smooth := contMDiff_id
  inverse_smooth := contMDiff_id
  preserves _ _ := Iff.rfl

def map (a : DirectDiffeo o) : C(S,S) := ⟨a.e,a.smooth.continuous⟩

theorem homotopicOfIsotopy {a b : DirectDiffeo o} (h : SmoothlyIsotopic o a b) :
    ContinuousMap.Homotopic (map a) (map b) := by
  obtain ⟨H,h₀,h₁,hs,-⟩ := h
  exact homotopicOfSmoothCylinder (fun z => (H z.1).e z.2) hs
    (fun s => by rw [h₀]; rfl) (fun s => by rw [h₁]; rfl)

/-- Equality in the smooth isotopy quotient, not just one explicit
isotopy, suffices to obtain the homotopy used in marked rigidity. -/
theorem homotopicOfClass {a b : DirectDiffeo o} (h : isotopyClass o a = isotopyClass o b) :
    ContinuousMap.Homotopic (map a) (map b) := by
  let P : Quot (SmoothlyIsotopic o) → Prop :=
    Quot.lift (fun c => ContinuousMap.Homotopic (map a) (map c)) (by
      intro c d hcd
      have k := homotopicOfIsotopy hcd
      exact propext ⟨fun u => u.trans k,fun v => v.trans k.symm⟩)
  have h₀ : P (isotopyClass o a) := ContinuousMap.Homotopic.refl _
  rw [h] at h₀
  exact h₀

def Respects (o : SurfaceOrientation S) (m : S ≃ₜ X) (n : S ≃ₜ Z) (h : X ≃ₜ Z) : Prop :=
  ∃ a : DirectDiffeo o, isotopyClass o a = isotopyClass o (unitMark o) ∧
    ∀ s, h (m s) = n (a.e s)

theorem Respects.homotopic {m : S ≃ₜ X} {n : S ≃ₜ Z} {h : X ≃ₜ Z} (r : Respects o m n h) :
    ContinuousMap.Homotopic (⟨fun s => h (m s),h.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z)) := by
  obtain ⟨a,ha,he⟩ := r
  let N : C(S,Z) := ⟨n,n.continuous⟩
  have hh := (ContinuousMap.Homotopic.refl N).comp (homotopicOfClass ha)
  have e : (⟨fun s => h (m s),h.continuous.comp m.continuous⟩ : C(S,Z)) = N.comp (map a) :=
    ContinuousMap.ext he
  rw [e]
  exact hh

variable [ChartedSpace ℂ X] [ChartedSpace ℂ Z] [T2Space X] [CompactSpace X]

theorem unique {g : ℕ} (hx : ComplexAtlas X) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (m : S ≃ₜ X) (n : S ≃ₜ Z) (h k : X ≃ₜ Z)
    (hh : HolomorphicMap h) (hk : HolomorphicMap k.symm)
    (rh : Respects o m n h) (rk : Respects o m n k) : h = k :=
  markedRigidityOfSurfaceGenus hx hg h2 m n h k hh hk rh.homotopic rk.homotopic

end MarkedMaps
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
