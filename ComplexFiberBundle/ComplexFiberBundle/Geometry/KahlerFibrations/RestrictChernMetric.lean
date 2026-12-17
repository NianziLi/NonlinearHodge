import ComplexFiberBundle.Geometry.KahlerFibrations.RestrictPolarization

noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace Component

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type u} {L : LineAtlas n Y ι} {Ω η : Forms n Y} {U : TopologicalSpace.Opens Y}

open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

/-- In a chart wholly contained in the open submanifold the coefficients are unchanged. -/
def form (U : TopologicalSpace.Opens Y) (Ω : Forms n Y) : Forms n U :=
  fun c => Ω (up c)

omit [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [BorelSpace Y] in
theorem kahler (U : TopologicalSpace.Opens Y) (ho : Kahler Ω) :
    Kahler (form U Ω) := by
  refine ⟨fun c => ho.1 (up c),?_⟩
  intro c d x g hx hd hg he
  exact ho.2 (up c) (up d) x g hx hd hg (he.mono fun _ h => congrArg Subtype.val h)

/-- The restriction is in the first Chern class of the restricted line bundle.
Using a metric of the given curvature makes the exact correction vanish. -/
theorem chern [CompactSpace Y] [T2Space Y] (U : TopologicalSpace.Opens Y)
    (ho : Kahler Ω) (hL : InChernClass L Ω) : InChernClass (line U L) (form U Ω) := by
  obtain ⟨f,hf,he⟩ := chern_metric ho hL
  refine ⟨fun i => f i ∘ Subtype.val,0,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun i c x hx hi => hf.1 i (up c) x hx hi
  · exact fun i j y hi hj => hf.2 i j y.val hi hj
  · intro c _ x _
    exact contDiffAt_const
  · intro c d _ _ x _ _ v
    rfl
  · intro i c x hx hi v w
    change Ω (up c) x v w - ddc (f i) (up c) x v w = _
    rw [he i (up c) x hx hi,sub_self]
    simp [localExterior,altJet]

omit [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [BorelSpace Y] in
/-- Patch coefficients of a Kähler form depend only on the germ of the parametrization. -/
theorem germ (ho : Kahler Ω) {c d : Patch n Y} {x : Coord n} (hx : x ∈ c.dom)
    (hd : x ∈ d.dom) (he : c.param =ᶠ[𝓝 x] d.param) : Ω c x = Ω d x := by
  ext a b
  simpa using ho.2 c d x id hx hd (differentiableAt_id) he a b

end Component
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
