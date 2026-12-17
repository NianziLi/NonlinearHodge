import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsVariation
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsComparison

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

omit [Group G] in
theorem frameAtlas_map (U : FramedAtlas A j H u) {g : P ≃ₜ P}
    (hp : ∀ p, A.π (g p) = A.π p)
    (hR : ∀ p q, g (A.R q p) = A.R q (g p)) (hf : transportsTensor A u v g) :
    Nonempty (FramedAtlas A j H v) := by
  refine ⟨⟨fun i => g ∘ U.σ i,U.φ,fun i z hz => (U.frame i z hz).map hp hf,U.hol,?_⟩⟩
  intro i k x hi hk
  obtain ⟨q,hq,he⟩ := U.glue i k x hi hk
  refine ⟨q,hq,?_⟩
  filter_upwards [he] with y hy
  simp only [Function.comp_apply,hy,hR]

omit [Group G] in
theorem frameAtlas_gauge (hg : gaugeIso A u v) :
    Nonempty (FramedAtlas A j H u) ↔ Nonempty (FramedAtlas A j H v) := by
  obtain ⟨g,hp,hR,h₁,h₂⟩ := hg
  constructor
  · rintro ⟨U⟩
    exact frameAtlas_map U hp hR h₁
  · rintro ⟨V⟩
    apply frameAtlas_map V (g := g.symm) _ _ h₂
    · intro p
      simpa only [g.apply_symm_apply] using (hp (g.symm p)).symm
    · intro p q
      apply g.injective
      rw [g.apply_symm_apply,hR,g.apply_symm_apply]

/-- The one-point holomorphic frame condition passes from a class
to every actual tensor in that class, on the same refinement. -/
theorem atlas_for_representative (w : Fiber F A j.e H e)
    (r : Subtype (stablePair A j.e H e F)) (hr : Quot.mk _ r = w.val) :
    ∃ l : CurveAtlas S (κ × ℂ), Refines j l Prod.fst ∧
      Nonempty (FramedAtlas A l H r.val) := by
  obtain ⟨s,hs,l,R,U⟩ := fiber_refinement (j := j) w
  let D : stableClasses A j.e H e F → Prop :=
    Quot.lift (fun z : Subtype (stablePair A j.e H e F) => Nonempty (FramedAtlas A l H z.val))
      (fun _ _ hg => propext (frameAtlas_gauge hg))
  have hU : D (Quot.mk _ s) := U
  refine ⟨l,R,?_⟩
  change D (Quot.mk _ r)
  rwa [hr,← hs]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
