import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilNilpotentPairing

/-! # Restriction of holomorphic bundle and curve frames

The restriction keeps the same coordinate maps, so the component
derivatives and the trace test restrict without correction terms.
-/

noncomputable section

open TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {S ι κ V W : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Use the original charts on the smaller open sets. -/
def CurveFrames.restrict (e : CurveFrames O J) {U : κ → Opens S}
    (r : κ → ι) (sub : ∀ a, U a ≤ O (r a)) :
    CurveFrames U (fun a b => J (r a) (r b)) where
  chart a := (e.chart (r a)).restrOpen (U a) (U a).isOpen
  source a := by
    rw [OpenPartialHomeomorph.restrOpen_source, e.source, Set.inter_eq_right.mpr (sub a)]
  hol a := (e.hol (r a)).mono (sub a)
  invHol a := (e.invHol (r a)).mono (fun _ hx => hx.1)
  change a b s ha hb := e.change _ _ s (sub a ha) (sub b hb)

theorem CurveFrames.D_restrict (e : CurveFrames O J) {U : κ → Opens S}
    (r : κ → ι) (sub : ∀ a, U a ≤ O (r a)) (a : κ) (f : S → V) (s : S) (_hs : s ∈ U a) :
    (e.restrict r sub).D a f s = e.D (r a) f s := rfl

/-- The transition matrices are restricted by reindexing. -/
def Bundle.restrict (A : Bundle O V) {U : κ → Opens S}
    (r : κ → ι) (sub : ∀ a, U a ≤ O (r a)) : Bundle U V where
  T a b := A.T (r a) (r b)
  hol a b := (A.hol _ _).mono (Set.inter_subset_inter (sub a) (sub b))
  refl a s ha := A.refl _ s (sub a ha)
  cocycle a b c s ha hb hc := A.cocycle _ _ _ s (sub a ha) (sub b hb) (sub c hc)

/-- The same restriction operation applies to local matrices of maps. -/
def Hom.restrict {A : Bundle O V} {B : Bundle O W} (L : Hom A B) {U : κ → Opens S}
    (r : κ → ι) (sub : ∀ a, U a ≤ O (r a)) : Hom (A.restrict r sub) (B.restrict r sub) where
  matrix a := L.matrix (r a)
  hol a := (L.hol _).mono (sub a)
  comm a b s ha hb := L.comm _ _ s (sub a ha) (sub b hb)

theorem atiyah_test_restrict [FiniteDimensional ℂ V] (e : CurveFrames O J)
    {A : Bundle O V} (L : Hom A A) {U : κ → Opens S}
    (r : κ → ι) (sub : ∀ a, U a ≤ O (r a)) :
    (atiyah (e.restrict r sub) (A.restrict r sub)).test (L.restrict r sub) =
      fun a b => (atiyah e A).test L (r a) (r b) := rfl

end NonlinearHodge.PaperGeometry.Weil.Remak
