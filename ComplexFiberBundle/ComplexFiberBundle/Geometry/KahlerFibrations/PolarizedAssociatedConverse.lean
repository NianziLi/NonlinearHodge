import ComplexFiberBundle.Geometry.KahlerFibrations.FrameInclusion
import ComplexFiberBundle.Geometry.KahlerFibrations.UnitaryFrameReduction

noncomputable section
open Filter Set Topology
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Presentation

variable {S X Y G : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] {ρ : G →* (Y ≃ₜ Y)} {f : X → S}
    {B T V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [ChartedSpace T X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    [CompactSpace Y] [T2Space Y]

/-- The principal bundle has its compact-open frame topology. The quotient
by the diagonal action is identified over the base by evaluation. Product
coordinates on the quotient recover the specified coordinates on X. -/
def FrameAtlas.Presents (B V : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace B S] [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    (A : FrameAtlas ρ f) : Prop :=
  letI := actionTopology ρ
  IsTopologicalGroup G ∧
  (Continuous A.proj ∧ Function.Surjective A.proj ∧
    Continuous (fun v : A.Frame × G => A.act v.1 v.2) ∧
    (∀ p, A.act p 1 = p) ∧
    (∀ p g k, A.act p (g*k) = A.act (A.act p g) k) ∧
    (∀ p g, A.proj (A.act p g) = A.proj p) ∧
    (∀ p q, A.proj p = A.proj q → ∃! g, A.act p g = q) ∧
    ∀ i, ∃ t : OpenPartialHomeomorph A.Frame (S × G),
      t.source = A.proj ⁻¹' A.U i ∧ t.target = A.U i ×ˢ univ ∧
      (∀ p, (t p).1 = A.proj p) ∧
      ∀ p, A.proj p ∈ A.U i → ∀ g, (t (A.act p g)).2 = (t p).2 * g) ∧
  (∃ g, RegularCocycle ℝ B V A g) ∧
  IsQuotientMap A.classOf ∧
  (∀ w u, A.Orbit w u ↔ A.ev w = A.ev u) ∧
  (∀ w, A.evalHomeo (A.classOf w) = A.ev w) ∧
  (∀ u, f (A.evalHomeo u) = A.associatedProj u) ∧
  (∀ i u, (A.productChart i u).2 = A.r i (A.evalHomeo u.val)) ∧
  ∀ i w, ((A.productChart i).symm w).val = A.classOf (A.sec i w.1,w.2)

theorem FrameAtlas.presents {A : FrameAtlas ρ f} (h : RegularFrames ℝ B T V A) :
    FrameAtlas.Presents B V A :=
  ⟨action_topologicalGroup ρ,A.frameTopology,regular_cocycle h,A.quotient_map,A.orbit_iff,
    A.evalHomeo_apply,A.evalHomeo_over,A.productChart_snd,A.productChart_symm⟩

end Presentation

variable {n : ℕ} {Y S X : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
  [TopologicalSpace S] [TopologicalSpace X] {ι : Type*} {L : LineAtlas n Y ι}
  {B T : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
  [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [ChartedSpace T X]
  {f : X → S} {A : FrameAtlas (evalGroup (polarizedGroup L)) f}

local notation "Z" => Coord n

/-- A smooth reduction to polarized isometric frames, with both actual
associated quotients and their comparison over the base. -/
def Realization (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [ChartedSpace T X]
    (m : RelativeMetric B L A) (η : Forms n Y) : Prop :=
  FrameAtlas.Presents B Z A ∧
  ∃ D : FrameAtlas (evalGroup (unitaryGroup L η)) f, RegularFrames ℝ B T Z D ∧
    FrameAtlas.Presents B Z D ∧
    (∀ p : S × C(Y,X),
      (∃ i, p.1 ∈ D.U i ∧ ∃ k : unitaryGroup L η, ∀ y, p.2 y = D.j i p.1 (evalGroup _ k y)) ↔
      ∃ j, p.1 ∈ A.U j ∧ ∃ g : polarizedGroup L,
        (∀ y, p.2 y = A.j j p.1 (evalGroup _ g y)) ∧ pull g.val (m.form j p.1) = η) ∧
    ∃ e : D.Frame → A.Frame, IsEmbedding e ∧
      (∀ p, A.proj (e p) = D.proj p) ∧
      (∀ p k, e (D.act p k) = A.act (e p) (Subgroup.inclusion (unitary_le L η) k)) ∧
      (∀ p y, A.ev (e p,y) = D.ev (p,y)) ∧
      (∀ p y, A.associatedChange D (D.classOf (p,y)) = A.classOf (e p,y)) ∧
      (∀ u, A.associatedProj (A.associatedChange D u) = D.associatedProj u) ∧
      ∀ u, A.evalHomeo (A.associatedChange D u) = D.evalHomeo u

theorem polarizedAssociatedOnComponents
    (h : RegularFrames ℝ B T Z A) (m : RelativeMetric B L A) (η : Forms n Y)
    (href : ∀ i : S, ∃ s, i ∈ connectedComponent s ∧ Matches L η (m.form s s)) :
    Realization T m η := by
  obtain ⟨D⟩ := m.corrections η href
  let K := D.atlas h
  have hloc (i : S) (s : S) (hs : s ∈ K.U i) :
      ∃ j, s ∈ A.U j ∧ ∃ g : polarizedGroup L, ∀ y, K.j i s y = A.j j s (evalGroup _ g y) := by
    obtain ⟨j,hj,g,hg,_⟩ := D.local_frame h i s hs
    exact ⟨j,hj,g,hg⟩
  obtain ⟨e,he,hp,ha,hv,_⟩ :=
    A.frame_inclusion K (Subgroup.inclusion (unitary_le L η)) (fun _ => rfl) hloc
  exact ⟨FrameAtlas.presents h,K,D.regular h,FrameAtlas.presents (D.regular h),D.frame_iff h,
    e,he,hp,ha,hv,fun p => A.associatedChange_class K p (e p) (hv p),
    A.associatedChange_over K,A.associatedChange_eval K⟩

/-- On a connected base any reference fiber supplies the model metric.
Every correction is obtained by radial transport in the original family. -/
theorem polarizedAssociatedConverse [PreconnectedSpace S]
    (h : RegularFrames ℝ B T Z A) (m : RelativeMetric B L A) (s₀ : S) :
    Realization T m (m.form s₀ s₀) := by
  apply polarizedAssociatedOnComponents h
  intro i
  exact ⟨s₀,by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,Matches.refl _ _⟩

section Holomorphic

private theorem forget_scalar {E U M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace U N]
    {g : M → N} {x : M}
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) ∞ g x) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,U) ∞ g x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

/-- With holomorphic polarized local products, the G-cocycle is jointly
holomorphic. The isometric reduction still has smooth transition maps. -/
theorem holomorphicPolarizedConverse [PreconnectedSpace S]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    (h : RegularFrames ℂ B T Z A) (m : RelativeMetric B L A) (s₀ : S) :
    (∃ g, RegularCocycle ℂ B Z A g) ∧ Realization T m (m.form s₀ s₀) := by
  refine ⟨regular_cocycle h,polarizedAssociatedConverse ?_ m s₀⟩
  refine ⟨fun x => forget_scalar (h.1 x),?_,fun i x hx => forget_scalar (h.2.2 i x hx)⟩
  intro i s hs y
  let : ChartedSpace (B × Z) (S × Y) := prodChartedSpace B S Z Y
  have hd := h.2.1 i s hs y
  rw [← modelWithCornersSelf_prod] at hd ⊢
  exact forget_scalar hd

end Holomorphic

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
