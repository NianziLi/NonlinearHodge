import ComplexFiberBundle.Geometry.HodgeVariation.TransverseCenter

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- The Banach models and the tests can vary with the center. After
solving in the transverse direction, the original partial function has
one ambient holomorphic witness throughout a neighborhood. -/
theorem transverse_partialHol {T : Parameter} (hT : IsOpen T.region)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : T.Pts → Option V}
    (G H N P : T.Pts → Type*)
    [∀ x, NormedAddCommGroup (G x)] [∀ x, NormedSpace ℂ (G x)] [∀ x, CompleteSpace (G x)]
    [∀ x, NormedAddCommGroup (H x)] [∀ x, NormedSpace ℂ (H x)] [∀ x, CompleteSpace (H x)]
    [∀ x, NormedAddCommGroup (N x)] [∀ x, NormedSpace ℂ (N x)] [∀ x, CompleteSpace (N x)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, NormedSpace ℂ (P x)] [∀ x, CompleteSpace (P x)]
    (hu : ∀ x d, u x = some d →
      ∃ (F : (G x × H x) × N x → N x) (F₁ : H x × P x → P x)
        (j : P x →L[ℂ] N x) (A : G x × (H x × P x) → (G x × H x) × N x)
        (Y : Coord T.dim → (G x × H x) × N x) (t : H x × P x → V),
        Levels F F₁ j ∧ Action F F₁ j A ∧ DifferentiableAt ℝ Y x.val ∧ Y x.val = 0 ∧
        (∀ᶠ y in 𝓝 x, F (Y y.val) = 0) ∧
        (∀ v, ∃ g : G x, Complex.I • fderiv ℝ Y x.val v -
          fderiv ℝ Y x.val (Complex.I • v) = ((g,0),0)) ∧
        DifferentiableWithinAt ℂ t {z | F₁ z = 0} 0 ∧
        ∀ᶠ p : T.Pts × (G x × (H x × P x)) in 𝓝 (x,0),
          F₁ p.2.2 = 0 → Y p.1.val = A p.2 → u p.1 = some (t p.2.2)) :
    PartialHol T u ∧ ∀ (Q : Parameter) (k : Q.Pts → T.Pts), ParamHol Q T k →
      PartialHol Q (fun y => u (k y)) := by
  have ho : PartialHol T u := by
    apply partialHol_of_center_derivatives hT
    intro x d hx
    obtain ⟨F,F₁,j,A,Y,t,h,a,hy,hz,hs,hd,ht,he⟩ := hu x d hx
    exact transverse_center h a x hy hz hs hd ht he
  exact ⟨ho,fun _ _ hk => ho.precomp hk⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
end
