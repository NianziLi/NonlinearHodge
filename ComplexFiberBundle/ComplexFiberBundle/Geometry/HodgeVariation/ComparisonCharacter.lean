import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonJoint

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace Universal

variable {s : S} (N : MarkedNeighborhood A s)
    {E Z ι κ η Δ B : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (φ : ↥N.domain → B)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)



variable (χ : ∀ b, Marked.AtBase J c K k b ≃ FiberSpace L (curveCoordinates A) s)
    (M : ComplexBase ↥N.domain) (T : ComplexBase B)
    (n : WithTop ℕ∞)

/-- Only the universal smooth product with the character variety is
used here, with that variety read in the central de Rham fiber.
There is no map from the varying curve family in this definition. -/
def ProductReadout : Prop :=
  ∀ z : Marked.Total J c K k, ∃ (U : GeometricChart (Marked.totalPlots J c K k T))
      (u : U.D.Pts) (R : QuotientChart L (curveCoordinates A)) (y : R.D.Pts),
    U.c u = z ∧ chartPoint R y = (character J c K k χ z).val ∧
    ∃ g : Coord U.D.dim → Coord R.D.dim,
      g u.val = y.val ∧ ContDiffAt ℝ n g u.val ∧
      ∀ᶠ w in 𝓝 u.val, ∃ (a : U.D.Pts) (b : R.D.Pts),
        a.val = w ∧ b.val = g w ∧
          chartPoint R b = (character J c K k χ (U.c a)).val

/-- Apply the pullback of stable Higgs families in the transported
charts, and only then read out the character. -/
theorem character_smooth
    (hφ : ComplexBase.Hol M T φ) (hχ : ProductReadout J c K k χ T n)
    (C : GeometricChart (sourcePlots N J c K k φ α M)) (x : C.D.Pts) :
    ∃ (R : QuotientChart L (curveCoordinates A)) (y : R.D.Pts),
      chartPoint R y = (character J c K k χ (toJoint N J c K k φ α (C.c x))).val ∧
      ∃ g : Coord C.D.dim → Coord R.D.dim,
        g x.val = y.val ∧ ContDiffAt ℝ n g x.val ∧
        ∀ᶠ w in 𝓝 x.val, ∃ (a : C.D.Pts) (b : R.D.Pts),
          a.val = w ∧ b.val = g w ∧
          chartPoint R b = (character J c K k χ (toJoint N J c K k φ α (C.c a))).val := by
  obtain ⟨U,u,R,y,hu,hy,g,hg,dg,eg⟩ := hχ (toJoint N J c K k φ α (C.c x))
  obtain ⟨l,hl,dl,el⟩ := toJoint_analytic N J c K k φ α M T hφ C U x u hu
  have ht : Tendsto l (𝓝 x.val) (𝓝 u.val) := hl ▸ dl.continuousAt.tendsto
  refine ⟨R,y,hy,g ∘ l,by rw [Function.comp_apply,hl,hg],?_,?_⟩
  · rw [← hl] at dg
    exact dg.comp _ (dl.of_le le_top)
  filter_upwards [el,ht.eventually eg] with w hw he
  obtain ⟨p,a,hp,ha,ea⟩ := hw
  obtain ⟨a',b,ha',hb,eb⟩ := he
  have haa : a' = a := Subtype.ext (ha'.trans ha.symm)
  rw [haa,ea] at eb
  exact ⟨p,b,hp,hb,eb⟩

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
