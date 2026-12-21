import NonlinearBKNMorphism.Geometry.HodgeVariation.OrderedDiskCover
import NonlinearBKNMorphism.Geometry.HodgeVariation.PeriodDiskPotentials
import NonlinearBKNMorphism.Geometry.HodgeVariation.PeriodDiskCorrections
import NonlinearBKNMorphism.Geometry.HodgeVariation.CharacterRankOfSurface

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped ContinuousMap ContDiff Manifold
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
variable {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- The geometric genus bound follows from the real-period definition of
genus used for the given smooth family. No comparison is assumed. -/
theorem geometricGenusOfSurfaceGenus {g : ℕ}
    (hx : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g) :
    GeometricGenusAtLeastTwo X := by
  let _ : ConnectedSpace X := hg.1
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨n,a,hcov,hpr,hov,han,hbig⟩ := orderedUnitCover hx
  obtain ⟨H,hH⟩ := PeriodAtlas.diskPotentials x a hcov hbig
  exact PeriodDisk.geometricGenusOfDiskPotentials hg h2 hx a han hcov hpr hov H hH

/-- Li–Sheng, proof of Theorem 6.32, source line 2851. A marked curve
isomorphism is unique even if the markings agree only up to continuous
homotopy. It suffices for h and the inverse of k to be holomorphic. -/
theorem markedRigidityOfSurfaceGenus {g : ℕ}
    (hx : ComplexAtlas X) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (m : S ≃ₜ X) (n : S ≃ₜ Z) (h k : X ≃ₜ Z)
    (hh : HolomorphicMap h) (hk : HolomorphicMap k.symm)
    (ih : ContinuousMap.Homotopic
      (⟨fun s => h (m s), h.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z)))
    (ik : ContinuousMap.Homotopic
      (⟨fun s => k (m s), k.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z))) : h = k := by
  have hg' := periodsThroughMarking m hg
  let _ : ConnectedSpace X := hg'.1
  exact markedCurveIsomorphismRigidity hx (geometricGenusOfSurfaceGenus hx hg' h2)
    m n h k hh hk ih ik

/-- One may also use the dimension of the
real character space of the fundamental group at one base point. -/
theorem markedRigidityOfCharacterRank [PathConnectedSpace S] {g : ℕ}
    (hx : ComplexAtlas X) (s : S)
    (hr : Module.finrank ℝ (SurfaceCharacters s) = 2*g) (h2 : 2 ≤ g)
    (m : S ≃ₜ X) (n : S ≃ₜ Z) (h k : X ≃ₜ Z)
    (hh : HolomorphicMap h) (hk : HolomorphicMap k.symm)
    (ih : ContinuousMap.Homotopic
      (⟨fun s => h (m s), h.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z)))
    (ik : ContinuousMap.Homotopic
      (⟨fun s => k (m s), k.continuous.comp m.continuous⟩ : C(S,Z))
      (⟨n,n.continuous⟩ : C(S,Z))) : h = k :=
  markedRigidityOfSurfaceGenus hx (hasGenusOfCharacterRank s (by omega) hr) h2 m n h k hh hk ih ik

/-- The original marking condition provides jointly smooth isotopies on
the closed cylinder. Orientation preservation and invertibility of every
intermediate map are unnecessary for uniqueness. -/
theorem markedRigidityOfSmoothIsotopies [ChartedSpace (ℝ × ℝ) S] {g : ℕ}
    (hx : ComplexAtlas X) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (m : S ≃ₜ X) (n : S ≃ₜ Z) (h k : X ≃ₜ Z)
    (hh : HolomorphicMap h) (hk : HolomorphicMap k.symm)
    (F G : ℝ × S → Z)
    (hf : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ × ℝ))) 𝓘(ℝ, ℂ) ∞
      F {z : ℝ × S | z.1 ∈ Set.Icc (0 : ℝ) 1})
    (hf0 : ∀ s, F (0,s) = h (m s)) (hf1 : ∀ s, F (1,s) = n s)
    (hg' : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ × ℝ))) 𝓘(ℝ, ℂ) ∞
      G {z : ℝ × S | z.1 ∈ Set.Icc (0 : ℝ) 1})
    (hg0 : ∀ s, G (0,s) = k (m s)) (hg1 : ∀ s, G (1,s) = n s) : h = k :=
  markedRigidityOfSurfaceGenus hx hg h2 m n h k hh hk
    (homotopicOfSmoothCylinder F hf hf0 hf1)
    (homotopicOfSmoothCylinder G hg' hg0 hg1)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
