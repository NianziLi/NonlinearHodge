import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicSquare

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Z α ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {P : Parameter} {x : P.Pts}

omit [FiniteDimensional ℂ Z] in
private theorem square_projection {K : Set ℂ} [CompactSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] (n : ℕ) {f : P.Pts → ℂ → (ℂ × Z) × Z}
    (l : (ℂ × Z) × Z →L[ℂ] ℂ) (F : ℂ × Coord P.dim → (ℂ × Z) × Z)
    (h : ∀ z ∈ K,
      (∀ᶠ y in 𝓝 (z,x.val), ContDiffAt ℝ ∞ F y ∧ DifferentiableAt ℂ (fun t => F (y.1,t)) y.2) ∧
      ∀ᶠ y in 𝓝 (z,x), F (y.1,y.2.val) = f y.2 y.1) :
    ∃ Y : Coord P.dim → PiLp 2 (fun _ : Index n => Lp ℂ 2 μ),
      (∀ᶠ t in 𝓝 x.val, DifferentiableAt ℂ Y t) ∧
      ∀ᶠ t in 𝓝 x, ∀ r, ∀ᵐ z : K ∂μ,
        Y t.val r z = spatial (dirs r) (fun w => l (f t w)) z.val := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨U,ho,hx,hf⟩ := window_neighborhood (x := x.val)
    (p := fun y => ContDiffAt ℝ ∞ F y ∧ DifferentiableAt ℂ (fun t => F (y.1,t)) y.2)
    hk (fun z hz => (h z hz).1)
  obtain ⟨V,hV,hx',he⟩ := window_neighborhood (x := x)
    (p := fun y => F (y.1,y.2.val) = f y.2 y.1) hk (fun z hz => (h z hz).2)
  let g := fun p : Coord P.dim × ℂ => l (F (p.2,p.1))
  have hg (t) (ht : t ∈ U) (z) (hz : z ∈ K) : ∀ᶠ w in 𝓝 z,
      ContDiffAt ℝ ∞ g (t,w) ∧ DifferentiableAt ℂ (fun a => g (a,w)) t := by
    filter_upwards [hf t ht z hz] with w hw
    refine ⟨?_,l.differentiableAt.comp t hw.2⟩
    exact (l.contDiff.restrict_scalars ℝ).contDiffAt.comp (t,w)
      (hw.1.comp (f := Prod.swap) (t,w) (contDiffAt_snd.prodMk contDiffAt_fst))
  obtain ⟨Y,hY⟩ := holomorphic_square μ n ho hg
  refine ⟨Y,(ho.eventually_mem hx).mono (fun t ht => (hY t ht).1),?_⟩
  filter_upwards [hV.mem_nhds hx',continuous_subtype_val.continuousAt (ho.mem_nhds hx)] with t ht hu
  intro r
  filter_upwards [(hY t.val hu).2 r] with z hz
  refine hz.trans (spatial_congr ?_ _)
  filter_upwards [he t ht z.val z.property] with w hw
  exact congrArg l hw

variable [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]

/-- Parameter extraction for a reduced analytic base. The coefficient
extensions need only be given separately on each compact disk and need
not agree off the parameter locus. -/
theorem paramAt_fullRows (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)]
    (n : ℕ) (i : α → ι) (f : P.Pts → ι → ℂ → (ℂ × Z) × Z) (x : P.Pts)
    (h : ∀ a, ∃ F : ℂ × Coord P.dim → (ℂ × Z) × Z, ∀ z ∈ W a,
      (∀ᶠ y in 𝓝 (z,x.val), ContDiffAt ℝ ∞ F y ∧ DifferentiableAt ℂ (fun t => F (y.1,t)) y.2) ∧
      ∀ᶠ y in 𝓝 (z,x), F (y.1,y.2.val) = f y.2 (i a) y.1) :
    ∃ g : P.Pts → FullArray Z μ n, ParamAt P g x ∧ ∀ᶠ t in 𝓝 x, FullRows i (g t) (f t) := by
  choose F hF using h
  have hl (a : α × Component Z) := square_projection (P := P) (x := x)
    (f := fun t => f t (i a.1)) (μ a.1) n (projection Z a.2) (F a.1) (hF a.1)
  choose Y hY he using hl
  let G := fun t : Coord P.dim => (WithLp.toLp 2 (fun a => Y a t) : FullArray Z μ n)
  refine ⟨fun t => G t.val,⟨G,?_,Eventually.of_forall (fun _ => rfl)⟩,?_⟩
  · filter_upwards [eventually_all.mpr hY] with t ht
    exact (differentiableAt_piLp 2).mpr ht
  · exact eventually_all.mpr he

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
