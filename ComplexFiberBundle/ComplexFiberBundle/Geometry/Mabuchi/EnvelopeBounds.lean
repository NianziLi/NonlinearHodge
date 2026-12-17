import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


variable {a : ℝ → Y → ℝ} {t : ℝ} {M : ℝ}

theorem Subgeodesic.adjust (ha : Subgeodesic Ω u v a) (m b : ℝ)
    {p q : Y → ℝ} (h₀ : ∀ y, u y + b ≤ p y) (h₁ : ∀ y, v y + (m+b) ≤ q y) :
    Subgeodesic Ω p q (fun t y => a t y + (m*t+b)) := by
  let L : (ℝ × Coord n) →L[ℝ] ℝ := m • ContinuousLinearMap.fst ℝ ℝ (Coord n)
  refine ⟨fun y => ?_,fun y => ?_,?_,?_,?_⟩
  · simpa using (add_le_add (ha.start y) (le_refl b)).trans (h₀ y)
  · simpa using (add_le_add (ha.finish y) (le_refl (m+b))).trans (h₁ y)
  · intro y
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx z hz α β hα hβ he
    have h := (ha.convex y).2 hx hz hα hβ he
    simp only [smul_eq_mul] at h ⊢
    linear_combination h - b * he
  · intro c
    exact (ha.smooth c).add (L.contDiff.contDiffOn.add contDiffOn_const)
  · intro c z hz r s w
    have hd := (ha.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds hz)
    change 0 ≤ 2 * Ω c z.2 w (Complex.I • w) +
      fderiv ℝ (fderiv ℝ (fun p => localPath c a p + (L p + b))) z (r,w) (r,w) +
      fderiv ℝ (fderiv ℝ (fun p => localPath c a p + (L p + b))) z (s,Complex.I • w) (s,Complex.I • w)
    rw [affine_hess (localPath c a) hd]
    exact ha.mixed c z hz r s w

theorem left_barrier (hu : Endpoint Ω u) (h : ∀ y, |u y - v y| ≤ M) :
    Subgeodesic Ω u v (fun t y => u y + (-M*t+0)) := by
  apply hu.affine
  · intro y; simp
  · intro y; linarith [(abs_le.mp (h y)).2]

theorem right_barrier (hv : Endpoint Ω v) (h : ∀ y, |u y - v y| ≤ M) :
    Subgeodesic Ω u v (fun t y => v y + (M*t + -M)) := by
  apply hv.affine
  · intro y; linarith [(abs_le.mp (h y)).1]
  · intro y; simp

variable [CompactSpace Y]

theorem endpoint_bound (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |u y - v y| ≤ M := by
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image (hu.smooth.1.sub hv.smooth.1).abs.continuousOn
  exact ⟨max 0 b,le_max_left _ _,fun y => (hb (mem_image_of_mem _ (mem_univ y))).trans
    (le_max_right _ _)⟩

theorem values_nonempty (hu : Endpoint Ω u) (hv : Endpoint Ω v) (t : ℝ) (y : Y) :
    (values Ω u v t y).Nonempty := by
  obtain ⟨_,_,hM⟩ := endpoint_bound hu hv
  exact ⟨_,_,left_barrier hu hM,rfl⟩

theorem envelope_le_chord (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) : envelope Ω u v t y ≤ chord u v t y := by
  apply csSup_le (values_nonempty hu hv t y)
  rintro r ⟨a,ha,rfl⟩
  exact ha.le_chord ht y

theorem envelope_start (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y) :
    envelope Ω u v 0 y = u y := by
  obtain ⟨_,_,hM⟩ := endpoint_bound hu hv
  exact le_antisymm
    (by simpa [chord] using envelope_le_chord hu hv (left_mem_Icc.mpr zero_le_one) y)
    (by simpa using (left_barrier hu hM).le_envelope (left_mem_Icc.mpr zero_le_one) y)

theorem envelope_finish (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y) :
    envelope Ω u v 1 y = v y := by
  obtain ⟨_,_,hM⟩ := endpoint_bound hu hv
  exact le_antisymm
    (by simpa [chord] using envelope_le_chord hu hv (right_mem_Icc.mpr zero_le_one) y)
    (by simpa using (right_barrier hv hM).le_envelope (right_mem_Icc.mpr zero_le_one) y)

theorem envelope_convex (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => envelope Ω u v t y) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx z hz α β hα hβ he
  apply csSup_le (values_nonempty hu hv _ y)
  rintro r ⟨a,ha,rfl⟩
  exact ((ha.convex y).2 hx hz hα hβ he).trans
    (add_le_add (mul_le_mul_of_nonneg_left (ha.le_envelope hx y) hα)
      (mul_le_mul_of_nonneg_left (ha.le_envelope hz y) hβ))

theorem envelope_compare (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    {p q : Y → ℝ} {A B : ℝ} (h₀ : ∀ y, u y ≤ p y + A) (h₁ : ∀ y, v y ≤ q y + B)
    (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) :
    envelope Ω u v t y ≤ envelope Ω p q t y + ((1-t)*A + t*B) := by
  apply csSup_le (values_nonempty hu hv t y)
  rintro r ⟨a,ha,rfl⟩
  have ha' := ha.adjust (A-B) (-A) (p := p) (q := q)
    (fun z => by linarith [h₀ z]) (fun z => by linarith [h₁ z])
  linarith [ha'.le_envelope ht y]

theorem envelope_contraction (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    {p q : Y → ℝ} (hp : Endpoint Ω p) (hq : Endpoint Ω q)
    {A B : ℝ} (h₀ : ∀ y, |u y - p y| ≤ A) (h₁ : ∀ y, |v y - q y| ≤ B)
    (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) :
    |envelope Ω u v t y - envelope Ω p q t y| ≤ (1-t)*A + t*B := by
  rw [abs_le]
  constructor
  · have h := envelope_compare hp hq (p := u) (q := v) (A := A) (B := B)
      (fun z => by linarith [(abs_le.mp (h₀ z)).1])
      (fun z => by linarith [(abs_le.mp (h₁ z)).1]) ht y
    linarith
  · have h := envelope_compare hu hv (p := p) (q := q) (A := A) (B := B)
      (fun z => by linarith [(abs_le.mp (h₀ z)).2])
      (fun z => by linarith [(abs_le.mp (h₁ z)).2]) ht y
    linarith

theorem midpoint_contraction (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    {p q : Y → ℝ} (hp : Endpoint Ω p) (hq : Endpoint Ω q)
    {A B : ℝ} (h₀ : ∀ y, |u y - p y| ≤ A) (h₁ : ∀ y, |v y - q y| ≤ B) (y : Y) :
    |envelope Ω u v (1/2) y - envelope Ω p q (1/2) y| ≤ (A+B)/2 := by
  linarith [envelope_contraction hu hv hp hq h₀ h₁
    (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) y]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}



def startSpeed (Ω : Forms n Y) (u v : Y → ℝ) (y : Y) :=
  sInf (slope (fun t => envelope Ω u v t y) 0 '' Ioo 0 1)

def finishSpeed (Ω : Forms n Y) (u v : Y → ℝ) (y : Y) :=
  sSup (slope (fun t => envelope Ω u v t y) 1 '' Ioo 0 1)

variable [CompactSpace Y] {M : ℝ}

theorem start_slope (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (h : ∀ y, |u y - v y| ≤ M) (y : Y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    -M ≤ slope (fun t => envelope Ω u v t y) 0 t ∧
      slope (fun t => envelope Ω u v t y) 0 t ≤ v y - u y := by
  have hs := (left_barrier hu h).le_envelope (Ioo_subset_Icc_self ht) y
  have he := envelope_le_chord hu hv (Ioo_subset_Icc_self ht) y
  rw [slope_def_field,sub_zero,envelope_start hu hv,le_div_iff₀ ht.1,div_le_iff₀ ht.1]
  unfold chord at he
  constructor <;> linarith

theorem finish_slope (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (h : ∀ y, |u y - v y| ≤ M) (y : Y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    v y - u y ≤ slope (fun t => envelope Ω u v t y) 1 t ∧
      slope (fun t => envelope Ω u v t y) 1 t ≤ M := by
  have hs := (right_barrier hv h).le_envelope (Ioo_subset_Icc_self ht) y
  have he := envelope_le_chord hu hv (Ioo_subset_Icc_self ht) y
  rw [slope_comm,slope_def_field,envelope_finish hu hv,le_div_iff₀ (sub_pos.mpr ht.2),
    div_le_iff₀ (sub_pos.mpr ht.2)]
  unfold chord at he
  constructor <;> linarith

theorem speeds_bound (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (h : ∀ y, |u y - v y| ≤ M) (y : Y) :
    -M ≤ startSpeed Ω u v y ∧ startSpeed Ω u v y ≤ v y - u y ∧
      v y - u y ≤ finishSpeed Ω u v y ∧ finishSpeed Ω u v y ≤ M := by
  have ne : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.mpr zero_lt_one
  have hmin : -M ∈ lowerBounds (slope (fun t => envelope Ω u v t y) 0 '' Ioo 0 1) := by
    rintro _ ⟨t,ht,rfl⟩
    exact (start_slope hu hv h y ht).1
  have hmax : M ∈ upperBounds (slope (fun t => envelope Ω u v t y) 1 '' Ioo 0 1) := by
    rintro _ ⟨t,ht,rfl⟩
    exact (finish_slope hu hv h y ht).2
  refine ⟨le_csInf (ne.image _) hmin,?_,?_,csSup_le (ne.image _) hmax⟩
  · obtain ⟨t,ht⟩ := ne
    exact (csInf_le ⟨_,hmin⟩ (mem_image_of_mem _ ht)).trans (start_slope hu hv h y ht).2
  · obtain ⟨t,ht⟩ := ne
    exact (finish_slope hu hv h y ht).1.trans (le_csSup ⟨_,hmax⟩ (mem_image_of_mem _ ht))

theorem speeds_uniform (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |startSpeed Ω u v y| ≤ M ∧ |finishSpeed Ω u v y| ≤ M := by
  obtain ⟨M,hm,h⟩ := endpoint_bound hu hv
  refine ⟨M,hm,fun y => ?_⟩
  obtain ⟨a,b,c,d⟩ := speeds_bound hu hv h y
  exact ⟨abs_le.mpr ⟨a,b.trans (c.trans d)⟩,abs_le.mpr ⟨a.trans (b.trans c),d⟩⟩

theorem start_deriv (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y) :
    HasDerivWithinAt (fun t => envelope Ω u v t y) (startSpeed Ω u v y) (Ioi 0) 0 := by
  obtain ⟨M,_,h⟩ := endpoint_bound hu hv
  have hb : BddBelow (slope (fun t => envelope Ω u v t y) 0 '' Ioo 0 1) := by
    refine ⟨-M,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (start_slope hu hv h y ht).1
  have hm := (envelope_convex hu hv y).monotoneOn_slope_gt (left_mem_Icc.mpr zero_le_one)
  have hsub : Ioo (0:ℝ) 1 ⊆ {y ∈ Icc (0:ℝ) 1 | 0 < y} := fun _ ht =>
    ⟨Ioo_subset_Icc_self ht,ht.1⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp only [mem_Ioi,lt_self_iff_false,not_false_eq_true,sdiff_singleton_eq_self]
  exact (hm.mono hsub).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr zero_lt_one) hb

theorem finish_deriv (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y) :
    HasDerivWithinAt (fun t => envelope Ω u v t y) (finishSpeed Ω u v y) (Iio 1) 1 := by
  obtain ⟨M,_,h⟩ := endpoint_bound hu hv
  have hb : BddAbove (slope (fun t => envelope Ω u v t y) 1 '' Ioo 0 1) := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (finish_slope hu hv h y ht).2
  have hm := (envelope_convex hu hv y).monotoneOn_slope_lt (right_mem_Icc.mpr zero_le_one)
  have hsub : Ioo (0:ℝ) 1 ⊆ {y ∈ Icc (0:ℝ) 1 | y < 1} := fun _ ht =>
    ⟨Ioo_subset_Icc_self ht,ht.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp only [mem_Iio,lt_self_iff_false,not_false_eq_true,sdiff_singleton_eq_self]
  exact (hm.mono hsub).tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr zero_lt_one) hb

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
