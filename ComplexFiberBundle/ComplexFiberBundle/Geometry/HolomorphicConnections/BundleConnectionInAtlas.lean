import ComplexFiberBundle.Geometry.HolomorphicConnections.HolomorphicBundleConnection

/-! # Bundle horizontal splittings in a prescribed adapted atlas -/

noncomputable section
open TopologicalSpace CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault

universe u
variable {X S E B V ι α κ : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} {T : OpenCover X α}
  (k : AdaptedFrames.Atlas (E := E) (B := B) f U V) (p : AdaptedFrames.Atlas (E := E) (B := B) f T V)

private def jointCover (U : OpenCover X ι) (T : OpenCover X α) : OpenCover X (ι ⊕ α) where
  U := Sum.elim U.U T.U
  covers x := by obtain ⟨i,hi⟩ := U.covers x; exact ⟨.inl i,hi⟩

private def jointAtlas : AdaptedFrames.Atlas (E := E) (B := B) f (jointCover U T) V where
  chart := Sum.elim k.chart p.chart
  base := Sum.elim k.base p.base
  source := fun i => by cases i with | inl i => exact k.source i | inr a => exact p.source a
  inBase := fun i => by cases i with | inl i => exact k.inBase i | inr a => exact p.inBase a
  adapted := fun i => by cases i with | inl i => exact k.adapted i | inr a => exact p.adapted a
  holomorphic := k.holomorphic
  totalD := fun i => by cases i with | inl i => exact k.totalD i | inr a => exact p.totalD a
  baseD := fun i => by cases i with | inl i => exact k.baseD i | inr a => exact p.baseD a
  total_derivative := fun i => by
    cases i with | inl i => exact k.total_derivative i | inr a => exact p.total_derivative a
  base_derivative := fun i => by
    cases i with | inl i => exact k.base_derivative i | inr a => exact p.base_derivative a

variable [FiniteDimensional ℂ B]
private def jointProductCover (P : BaseProductCover (κ := κ) p) :
    BaseProductCover (κ := κ) (jointAtlas k p) where
  opens := P.opens
  covers := P.covers
  charts j := Sum.inr '' P.charts j
  coversFiber j x hx := by
    obtain ⟨i,hi,hx⟩ := P.coversFiber j x hx
    exact ⟨.inr i, ⟨i,hi,rfl⟩,hx⟩
  transition j _ _ hi ha := by
    obtain ⟨i,hi,rfl⟩ := hi
    obtain ⟨a,ha,rfl⟩ := ha
    exact P.transition j i a hi ha

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]

/-- Local product lifts are holomorphic in any prescribed adapted atlas:
adjoin its charts to the product atlas before gluing, then restrict the
holomorphic Hom sections back to those original charts. -/
def saturatedSplittings_of_productAtlas (hinv : k.InverseHolomorphic) (hp : p.InverseHolomorphic)
    (P : BaseProductCover (κ := κ) p) :
    BaseObstruction.SaturatedSplittings (Calculus.underlyingFibrationMap (k := k))
      k.holomorphicSequence κ := by
  let K := jointAtlas k p
  have H : K.InverseHolomorphic := fun i => by
    cases i with | inl i => exact hinv i | inr a => exact hp a
  let Q := jointProductCover k p P
  let F := Calculus.underlyingFibrationMap (k := k)
  let L := Q.saturatedSplittings F rfl (K.homFrameTransitions H)
  refine ⟨L.U,L.covers, fun j => ⟨(L.lift j).val,?_⟩,L.right⟩
  intro x i hi
  exact (L.lift j).property x (Sum.inl i) hi

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) 1 Y]
  [IsManifold 𝓘(ℂ,B) 1 S]

/-- Holomorphic local trivializations give the local tangent splittings on
whole inverse images needed for the direct-image obstruction. The splittings
are holomorphic in the chosen adapted atlas. -/
def saturatedSplittings_of_trivializations (hinv : k.InverseHolomorphic)
    (t : κ → Bundle.Trivialization Y f) (cover : ∀ s, ∃ j, s ∈ (t j).baseSet)
    (hol : ∀ j, (t j).toOpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V))) :
    BaseObstruction.SaturatedSplittings (Calculus.underlyingFibrationMap (k := k))
      k.holomorphicSequence κ :=
  Classical.choice (by
    obtain ⟨_,p,hp,⟨P⟩⟩ := (HolomorphicProductCover.ofTrivializations t cover hol).exists_product_atlas
    exact ⟨k.saturatedSplittings_of_productAtlas p hinv hp P⟩)

/-- A holomorphic bundle has a relatively holomorphic pure connection
in the very same adapted atlas used to compute its tangent extension. -/
theorem exists_relative_in_atlas [T2Space S] [SigmaCompactSpace S] (hinv : k.InverseHolomorphic)
    (t : κ → Bundle.Trivialization Y f) (cover : ∀ s, ∃ j, s ∈ (t j).baseSet)
    (hol : ∀ j, (t j).toOpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V))) :
    ∃ n : (k.imageCalculus hinv).PureConnection, (k.imageCalculus hinv).RelativelyHolomorphic n := by
  exact (k.imageCalculus hinv).exists_relative_of_saturated
    (k.saturatedSplittings_of_trivializations hinv t cover hol) rfl

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas