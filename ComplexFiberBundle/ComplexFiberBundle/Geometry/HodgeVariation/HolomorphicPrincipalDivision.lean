import ComplexFiberBundle.Geometry.HodgeVariation.AdaptedOrbitEmbedding

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {P E X κ ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {j : CurveAtlas X κ} {D : Charts X (Fin 2 → ℝ) κ₀}
  {J : ι → E → E →L[ℝ] E} {L : Subgroup G} {R : Set P}


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Holomorphicity of a principal division map on two curves in the
total space. The real differentiability of the ratio is sufficient. -/
theorem fixedPair.holomorphic_division (pr : Principal A D H)
    (hc : ComplexSemisimple H e) {u : FixedTensor ι E Z} (hp : fixedPair A H e F u)
    {z : ℂ} (s : ℂ → P) (g : ℂ → G) (hg : RealGroupAt H g z)
    (hs : ContinuousAt s z)
    (ds : ∀ i, s z ∈ (A.c i).source →
      DifferentiableAt ℝ (A.c i ∘ s) z ∧ ∀ v : ℂ,
      fderiv ℝ (A.c i ∘ s) z (Complex.I*v) =
        u.J i (A.c i (s z)) (fderiv ℝ (A.c i ∘ s) z v))
    (dt : let t := fun w => A.R (g w) (s w)
      ∀ l, t z ∈ (A.c l).source →
        DifferentiableAt ℝ (A.c l ∘ t) z ∧ ∀ v : ℂ,
        fderiv ℝ (A.c l ∘ t) z (Complex.I*v) =
          u.J l (A.c l (t z)) (fderiv ℝ (A.c l ∘ t) z v)) :
    GroupAt H g z := by
  let t := fun w => A.R (g w) (s w)
  obtain ⟨i,hi⟩ := A.cover (s z)
  obtain ⟨l,hl⟩ := A.cover (t z)
  obtain ⟨T⟩ := pr.patches (A.π (s z))
  refine ⟨hg.1,fun k hk => ?_⟩
  obtain ⟨C,C',_,_,hd⟩ := hp.2.1 0 (mem_univ _) i l k (s z) (g z) hi hk hl
  let a := fun w => C.chart (0,A.c i (s w))
  let b := H.c k ∘ g
  let f := C.actAt C' H k
  have ha : DifferentiableAt ℂ a z :=
    C.section_holomorphic (s := A.c i ∘ s) (ds i hi).1 (ds i hi).2
  have hₜ := C'.section_holomorphic (s := A.c l ∘ t) (dt l hl).1 (dt l hl).2
  have hy : DifferentiableAt ℂ (fun w => f (a w,b w)) z := by
    apply hₜ.congr_of_eventuallyEq
    have hw : ContinuousAt (fun w => ((0 : Fin 0 → ℂ), A.c i (s w))) z :=
      continuousAt_const.prodMk ((ds i hi).1.continuousAt)
    filter_upwards [hg.1 ((H.c k).open_source.mem_nhds hk),
      hs ((A.c i).open_source.mem_nhds hi),hw (C.chart.open_source.mem_nhds C.mem)] with w h₁ h₂ h₃
    simp only [a,b,f,t,AdaptedChart.actAt,Function.comp_apply,C.chart.left_inv h₃,
      (H.c k).left_inv h₁,(A.c i).left_inv h₂]
  let r := C'.readAt H T k
  have hr : DifferentiableAt ℝ r (f (a z,b z)) := by
    have he : f (a z,b z) = C'.chart (0,A.c l (A.R (g z) (s z))) := by
      exact (C.actAt_eq C' hi (k := k) (H := H) (H.c k (g z))).trans (by rw [(H.c k).left_inv hk])
    rw [he]
    exact C'.readAt_diff pr hc T T.mem hl hk
  exact holomorphic_last_variable (a := a) (b := b) (f := f) ha (hg.2 k hk) hd hy r hr
    (C.readAt_left C' pr T T.mem hi hl hk)


end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
