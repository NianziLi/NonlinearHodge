import ComplexFiberBundle.Geometry.HodgeVariation.MarkedTotalClassMap

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]

/-- A smooth oriented trivialization with the induced complex structures
on the fibers expressed by inclusion and local extensions of coordinates. -/
structure RegularMark (W K : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [ChartedSpace W B] [ChartedSpace K Y]
    (o : SurfaceOrientation S) (m : ∀ b, S ≃ₜ Fiber p b) where
  direct : ∀ b, DirectMark o (m b)
  smooth : ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,Plane))) 𝓘(ℝ,K) ∞
    (fun z : B × S => (m z.1 z.2).val)
  ρ : Y → S
  inverse : ∀ b s, ρ (m b s).val = s
  inverseSmooth : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,Plane) ∞ ρ
  inclusion : ∀ b, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,K) 1 (Subtype.val : Fiber p b → Y)
  restrict : ∀ b (y : Fiber p b), ∃ h : Y → ℂ,
    ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,ℂ) 1 h y.val ∧ ∀ᶠ z in 𝓝 y, h z.val = chartAt ℂ y z

/-- An isomorphism onto a pullback, with local holomorphic representatives
of its inverse in the product. No joint smoothness of the change of
markings or holomorphicity of the fiber homeomorphisms is assumed. -/
structure RelativeIso (W V K L : Type*)
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [ChartedSpace W B] [ChartedSpace V T] [ChartedSpace K Y] [ChartedSpace L Z]
    (m : ∀ z, S ≃ₜ Fiber p z) (n : ∀ t, S ≃ₜ Fiber q t)
    {x : B} {y : T} (f : Fiber p x ≃ₜ Fiber q y) where
  U : Opens B
  mem : x ∈ U
  base : B → T
  center : base x = y
  analytic : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) 1 base z
  iso : ∀ z : U, Fiber p z.val ≃ₜ Fiber q (base z.val)
  atCenter : ∀ w, (iso ⟨x,mem⟩ w).val = (f w).val
  map : Y → Z
  hol : ∀ w, p w ∈ U → ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,L) 1 map w
  agrees : ∀ (z : U) (w : Fiber p z.val), map w.val = (iso z w).val
  back : B × Z → Y
  back_hol : ∀ t ∈ U, ∀ z : Fiber q (base t), ∃ G : B × Z → Y,
    ∀ᶠ w in 𝓝 (t,z.val), ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 G w ∧
      (q w.2 = base w.1 → G w = back w)
  back_agrees : ∀ t : U, ∀ z : Fiber q (base t.val), back (t.val,z.val) = ((iso t).symm z).val

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
