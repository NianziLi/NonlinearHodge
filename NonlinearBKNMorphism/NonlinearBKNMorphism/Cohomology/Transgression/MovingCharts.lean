import NonlinearBKNMorphism.Cohomology.Transgression.SmoothFamilies
import NonlinearBKNMorphism.Cohomology.Transgression.LocalBeta

/-!
# Local moving immersion charts for Theorem 5.35

In the chart centered at x, compute the top symplectic power on a
fixed basis of the parameter space. Its ratio to the initial power is
unchanged by a time-independent change of basis at each nearby point.
Only scalar overlaps between charts are used. Neither the tangent
frames nor the ambient Darboux coordinates need to be global.
-/

noncomputable section
namespace NonlinearBKNMorphism.Transgression

open MeasureTheory Filter Topology Coupling

variable {V E X L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {k : ℕ}

namespace ImmersionChart

variable (D : ImmersionChart V E k)

/-- The spatial derivative, taken at any parameter in this chart. -/
def spatial (i : Fin (2*k)) (q : ℝ × V) : E :=
  fderiv ℝ D.corrected q (0,D.frame i)

/-- Alternating expansion in the single basis chosen at the center. -/
def topPower (q : ℝ × V) : ℝ :=
  ∑ π : Equiv.Perm (Fin (2*k)), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    ∏ i : Fin k, symp (D.spatial (π ⟨2*i.val, by omega⟩) q)
                       (D.spatial (π ⟨2*i.val+1, by omega⟩) q)

theorem topPower_jet (t : ℝ) : D.topPower (t,0) = D.jet.volume t := by
  simp only [topPower, spatial, NormalJet.volume, jet, Prod.smul_mk, smul_zero,
    smul_eq_mul, mul_one]

theorem topPower_smooth : ContDiffAt ℝ 1 D.topPower 0 := by
  have h (i) : ContDiffAt ℝ 1 (D.spatial i) 0 :=
    (D.corrected_smooth.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  unfold topPower
  refine ContDiffAt.sum fun π _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
  exact Complex.imCLM.contDiff.contDiffAt.comp _ ((h _).inner ℂ (h _))

/-- The density relative to the volume in the initial slice at the
same spatial point. -/
def volumeRatio (q : ℝ × V) : ℝ := D.topPower q / D.topPower (0,q.2)

theorem volumeRatio_smooth (h : D.jet.volume 0 ≠ 0) :
    ContDiffAt ℝ 1 D.volumeRatio 0 := by
  have hh : D.topPower (0,0) ≠ 0 := by rwa [D.topPower_jet]
  exact D.topPower_smooth.div (D.topPower_smooth.comp (f := fun q : ℝ × V => ((0 : ℝ),q.2)) 0
    (contDiffAt_const.prodMk contDiffAt_snd)) hh

end ImmersionChart

variable [TopologicalSpace X] [ChartedSpace V X]
    {A K : X → E} {m : X → ℝ} (T : Transported V k A K m)

namespace Transported

/-- Overlap tests for the local normal parametrizations. The factor c
is the spatial change of volume basis, common to both time slices.
There is no sign restriction on c. -/
structure Coherent : Prop where
  smooth : ∀ x, ContDiffAt ℝ 1 (T.H x) (0,(T.chart x).j (0,0))
  overlap : ∀ x : X, ∀ᶠ p : ℝ × V in 𝓝 (0,chartAt V x x),
    let y := (chartAt V x).symm p.2
    let u := p.2 - chartAt V x x
    T.H y (p.1,(T.chart y).corrected (p.1,0)) =
      T.H x (p.1,(T.chart x).corrected (p.1,u)) ∧
    T.H y (p.1,(T.chart y).corrected (0,0)) =
      T.H x (p.1,(T.chart x).corrected (0,u)) ∧
    ∃ c : ℝ, c ≠ 0 ∧ (T.chart y).jet.volume p.1 = c * (T.chart x).topPower (p.1,u) ∧
      (T.chart y).jet.volume 0 = c * (T.chart x).topPower (0,u)

variable [CompactSpace X] {T}

theorem Coherent.regular (h : T.Coherent) : T.variation.Regular := by
  have center (x : X) : ContDiffAt ℝ 1
      (fun p : ℝ × V => (p.1,p.2 - chartAt V x x)) (0,chartAt V x x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
  have result (x : X) (t : ℝ × V → ℝ) (ht : ContDiffAt ℝ 1 t 0) (ht₀ : t 0 = 0) :
      ContDiffAt ℝ 1 (fun p : ℝ × V => T.H x (p.1,(T.chart x).corrected (t p,p.2))) 0 := by
    have ht' : ContDiffAt ℝ 1 (fun p : ℝ × V => (t p,p.2)) 0 := ht.prodMk contDiffAt_snd
    have hc : ContDiffAt ℝ 1 (T.chart x).corrected (t 0, (0 : V)) := by
      rw [ht₀]
      exact (T.chart x).corrected_smooth.of_le (by norm_num)
    have hd : ContDiffAt ℝ 1 (T.H x) (0,(T.chart x).corrected (t 0, (0 : V))) := by
      rw [ht₀, ImmersionChart.corrected, Function.comp_apply, ImmersionChart.initial]
      exact h.smooth x
    exact hd.comp (f := fun p : ℝ × V => (p.1,(T.chart x).corrected (t p,p.2))) 0
      (contDiffAt_fst.prodMk (hc.comp (f := fun p : ℝ × V => (t p,p.2)) 0 ht'))
  have atCenter (x : X) {f : ℝ × V → ℝ} (hf : ContDiffAt ℝ 1 f 0) :
      ContDiffAt ℝ 1 (fun p : ℝ × V => f (p.1,p.2 - chartAt V x x)) (0,chartAt V x x) := by
    have hh : ContDiffAt ℝ 1 f (0, chartAt V x x - chartAt V x x) := by
      rw [sub_self]
      exact hf
    exact hh.comp (f := fun p : ℝ × V => (p.1,p.2 - chartAt V x x)) _ (center x)
  constructor
  · apply TimeC1.of_charts (V := V)
    intro x
    exact (atCenter x (result x Prod.fst contDiffAt_fst rfl)).congr_of_eventuallyEq
      ((h.overlap x).mono fun _ hp => hp.1)
  · apply TimeC1.of_charts (V := V)
    intro x
    apply (atCenter x ((T.chart x).volumeRatio_smooth (T.nondegenerate x))).congr_of_eventuallyEq
    filter_upwards [h.overlap x] with p hp
    obtain ⟨c,hc,hm,hf⟩ := hp.2.2
    simp only [variation, NormalJet.density, ImmersionChart.volumeRatio, hm, hf,
      mul_div_mul_left _ _ hc]
  · apply TimeC1.of_charts (V := V)
    intro x
    exact (atCenter x (result x (fun _ => 0) contDiffAt_const rfl)).congr_of_eventuallyEq
      ((h.overlap x).mono fun _ hp => hp.2.1)


/-- Positivity persists on one common time interval, even when the
initial chart frames have mixed orientations. -/
theorem Coherent.positive (h : T.Coherent) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, 0 < (T.chart x).jet.density t := by
  let D := {p : ℝ × X | 0 < (T.chart p.2).jet.density p.1}
  obtain ⟨d,hd⟩ := h.regular.volume
  have hsub : ({0} : Set ℝ) ×ˢ (Set.univ : Set X) ⊆ interior D := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    have h₀ : 0 < (T.chart x).jet.density 0 := by
      rw [NormalJet.density, div_self (T.nondegenerate x)]
      exact zero_lt_one
    exact mem_interior_iff_mem_nhds.mpr ((hd.self_of_nhds x).1.preimage_mem_nhds
      (Ioi_mem_nhds h₀))
  obtain ⟨u,v,hu,_,h₀,hv,hsub'⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hsub
  filter_upwards [hu.mem_nhds (h₀ (Set.mem_singleton _))] with t ht x
  exact show (t,x) ∈ D from interior_subset (hsub' ⟨ht,hv (Set.mem_univ x)⟩)

end Transported

variable [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] {c : X → Components E}

/-- A pair with scalar transition laws, before computing any derivatives
of the integrated functions. -/
structure MovingPair (V L : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V X] [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]
    (k : ℕ) (c : X → Components E) where
  d : X → Direction E L
  P : Transported V k (fun y => realA (c y)) (fun y => imagK (c y)) (fun y => alongX (d y))
  Q : Transported V k (fun y => imagA (c y)) (fun y => realK (c y)) (fun y => alongY (d y))
  fieldY : ∀ y, P.ambient y = (d y).ev (d y).ky
  fieldX : ∀ y, Q.ambient y = (d y).ev (d y).kx
  sameImage : ∀ y, (P.chart y).F 0 = (Q.chart y).F 0
  samePoint : ∀ y, (P.chart y).j (0,0) = (Q.chart y).j (0,0)
  pCharts : P.Coherent
  qCharts : Q.Coherent

def MovingPair.toParallel [CompactSpace X] (D : MovingPair V L k c) : ParallelPair V L k c :=
  ⟨D.d, D.P, D.Q, D.fieldY, D.fieldX, D.sameImage, D.samePoint,
    D.pCharts.regular, D.qCharts.regular⟩

end NonlinearBKNMorphism.Transgression
