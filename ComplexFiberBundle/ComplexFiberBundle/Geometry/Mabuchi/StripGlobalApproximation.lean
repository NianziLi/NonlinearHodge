import ComplexFiberBundle.Geometry.Mabuchi.StripBlend
import ComplexFiberBundle.Geometry.Mabuchi.RoofPartition
import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationPull

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripSum

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {U : ℝ → Y → ℝ}

structure ApproxOn (Ω : Forms n Y) (U : ℝ → Y → ℝ) (O : Set Y)
    (V : ℕ → ℝ → Y → ℝ) : Prop where
  smooth : ∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom → c.param p.2 ∈ O →
    ContDiffAt ℝ ∞ (localPath c (V j)) p
  approx : ∀ (c : Patch n Y) (K : Set (Coord n)), IsCompact K → K ⊆ c.dom →
    MapsTo c.param K O → LocalApproximation (Ω c) (localPath c U) K (fun j => localPath c (V j))

variable {ι : Type*} [Fintype ι] {O : ι → Set Y} {V : ι → ℕ → ℝ → Y → ℝ}
   {w : ι → Y → ℝ}
   (ho : ∀ i, IsOpen (O i)) (hw : ∀ i, SmoothPotential (n := n) (w i))
   (hn : ∀ i y, 0 ≤ w i y) (hs : ∀ y, ∑ i, w i y = 1)
   (hsub : ∀ i, tsupport (w i) ⊆ O i) (hv : ∀ i, ApproxOn Ω U (O i) (V i))

def weighted (w : ι → Y → ℝ) (V : ι → ℕ → ℝ → Y → ℝ) (j : ℕ) (s : ℝ) (y : Y) : ℝ :=
  ∑ i, w i y * V i j s y

private theorem vanish (c : Patch n Y) {p : StripPoint n} (hp : p.2 ∈ c.dom)
    {v : Y → ℝ} (h : c.param p.2 ∉ tsupport v) :
    ∀ᶠ q in 𝓝 p, v (c.param q.2) = 0 := by
  have hc := (c.hol _ hp).continuousAt.comp (continuousAt_snd (p := p))
  filter_upwards [hc.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with q hq
  exact image_eq_zero_of_notMem_tsupport hq

include hw hsub hv in
theorem weighted_smooth (j : ℕ) (c : Patch n Y) (p : StripPoint n) (hp : p.2 ∈ c.dom) :
    ContDiffAt ℝ ∞ (localPath c (weighted w V j)) p := by
  apply ContDiffAt.sum
  intro i _
  by_cases hi : c.param p.2 ∈ O i
  · have hχ : ContDiffAt ℝ ∞ (fun q : StripPoint n => w i (c.param q.2)) p :=
      ((hw i).2 c |>.contDiffAt (c.openDom.mem_nhds hp)).comp p contDiffAt_snd
    exact hχ.mul ((hv i).smooth j c p hp hi)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [vanish c hp (fun h => hi (hsub i h))] with q hq
  exact show w i (c.param q.2) * _ = 0 from by rw [hq,zero_mul]

include ho hw hn hs hsub hv in
theorem weighted_approx (c : Patch n Y) (K : Set (Coord n)) (hK : IsCompact K)
    (hd : K ⊆ c.dom) :
    LocalApproximation (Ω c) (localPath c U) K (fun j => localPath c (weighted w V j)) := by
  classical
  let P := fun D => LocalApproximation (Ω c) (localPath c U) D
    (fun j => localPath c (weighted w V j))
  apply hK.induction_on (p := P) LocalApproximation.empty
    (fun _ _ h h' => LocalApproximation.mono h' h)
    (fun _ _ h h' => LocalApproximation.union h h')
  intro z hz
  have hc := (c.hol _ (hd hz)).continuousAt
  have hI : ∃ i, c.param z ∈ O i := by
    by_contra! h
    have he (i) : w i (c.param z) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hi => h i (hsub i hi))
    have h0 := hs (c.param z)
    simp [he] at h0
  obtain ⟨k,hk⟩ := hI
  let _ : Nonempty ι := ⟨k⟩
  let b := fun i => if c.param z ∈ O i then i else k
  have hb (i) : c.param z ∈ O (b i) := by
    unfold b
    split <;> assumption
  have hgood : ∀ᶠ y in 𝓝 z, ∀ i, c.param y ∈ O (b i) ∧
      (c.param z ∉ O i → c.param y ∉ tsupport (w i)) := by
    apply Filter.eventually_all.mpr
    intro i
    have h₁ := hc.eventually ((ho _).mem_nhds (hb i))
    by_cases hi : c.param z ∈ O i
    · exact h₁.mono fun _ h => ⟨h,fun h' => (h' hi).elim⟩
    have hx : c.param z ∈ (tsupport (w i))ᶜ := fun h => hi (hsub i h)
    filter_upwards [h₁,hc.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)] with y hy hy'
    exact ⟨hy,fun _ => hy'⟩
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.openDom.mem_nhds (hd hz)) hgood)
  let B := closedBall z r
  have hB : IsCompact B := isCompact_closedBall _ _
  have hm : B ⊆ c.dom := fun _ h => (hball h).1
  let a : ι → StripPoint n → ℝ := fun i p => w i (c.param p.2)
  let u : ι → ℕ → StripPoint n → ℝ := fun i j => localPath c (V (b i) j)
  have hu (i) : LocalApproximation (Ω c) (localPath c U) B (u i) :=
    (hv (b i)).approx c B hB hm (fun _ hy => ((hball hy).2 i).1)
  have ha (i) (p) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ B) : ContDiffAt ℝ ∞ (a i) p :=
    ((hw i).2 c |>.contDiffAt (c.openDom.mem_nhds (hm hp.2))).comp p contDiffAt_snd
  refine ⟨B,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr),?_⟩
  apply (blended hu ha (fun p => hs _) (fun i p => hn i _) hB).congr
    (fun _ _ => EventuallyEq.rfl)
  intro j p hp
  have he : ∀ᶠ q in 𝓝 p, ∀ i, a i q * u i j q =
      w i (c.param q.2) * V i j q.1 (c.param q.2) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : c.param z ∈ O i
    · have e : b i = i := ite_eq_left hi
      exact Eventually.of_forall fun q => by simp [a,u,e,localPath]
    filter_upwards [vanish c (hm hp) (((hball hp).2 i).2 hi)] with q hq
    simp [a,hq]
  exact he.mono fun _ h => Finset.sum_congr rfl fun i _ => h i

open NonlinearHodge.PaperGeometry.Submersion

variable [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

theorem assemble (h : ∀ y : Y, ∃ O V, IsOpen O ∧ y ∈ O ∧ ApproxOn Ω U O V) :
    ∃ V, ApproxOn Ω U univ V := by
  classical
  choose T W ho hy hw using h
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover T ho
    (fun x _ => mem_iUnion.mpr ⟨x,hy x⟩)
  let R : J → Set Y := fun i => T i.val
  have hR : univ ⊆ ⋃ i : J, R i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hJ hx)
    obtain ⟨hij,hi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hij⟩,hi⟩
  have : IsManifold 𝓘(ℝ,Coord n) ∞ Y := underlyingRealManifold
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,Coord n)) isClosed_univ R (fun i => ho _) hR
  let χ : J → Y → ℝ := fun i => ρ i
  have hs (x : Y) : ∑ i, χ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hχ (i : J) : SmoothPotential (n := n) (χ i) := RoofPartition.potential (ρ i).property
  have hsub (i : J) : tsupport (χ i) ⊆ R i := hρ i
  have hV (i : J) : ApproxOn Ω U (R i) (W i.val) := hw _
  refine ⟨weighted χ (fun i => W i.val),fun j c p hp _ =>
    weighted_smooth hχ hsub hV j c p hp,?_⟩
  intro c K hK hd _
  exact weighted_approx (fun i => ho _) hχ ρ.nonneg hs hsub hV c K hK hd

end StripSum
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripSum

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {U : ℝ → Y → ℝ}

private theorem change_patch (c d : Patch n Y) (k : Y → Coord n)
    (hk : ∀ z ∈ d.dom, k (d.param z) = z ∧
      MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) k (d.param z))
    {z : Coord n} (hz : z ∈ c.dom) (hy : c.param z ∈ d.param '' d.dom) :
    ContDiffAt ℂ ∞ (k ∘ c.param) z ∧ ∀ᶠ x in 𝓝 z, c.param x = d.param (k (c.param x)) := by
  have hs : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ (k ∘ c.param) x ∧
      c.param x = d.param (k (c.param x)) := by
    filter_upwards [c.openDom.mem_nhds hz,
      (c.hol _ hz).continuousAt.tendsto (d.openImage.mem_nhds hy)] with x hx hx'
    obtain ⟨w,hw,he⟩ := hx'
    have h := hk w hw
    rw [he] at h
    exact ⟨mdifferentiableAt_iff_differentiableAt.mp (h.2.comp x (c.hol _ hx)),
      by rw [h.1,he]⟩
  obtain ⟨S,hS,ho,hz'⟩ := _root_.mem_nhds_iff.mp hs
  exact ⟨(differentiableOn_contDiffOn_complex ho
    (show DifferentiableOn ℂ (k ∘ c.param) S from fun _ hx =>
      (hS hx).1.differentiableWithinAt)).contDiffAt (ho.mem_nhds hz'), hs.mono fun _ h => h.2⟩

theorem patch_approx (hΩ : Kahler Ω) (d : Patch n Y) {D : Set (Coord n)}
    (hD : IsOpen D) (hd : D ⊆ d.dom)
    (hdf : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ D, HasFDerivWithinAt (localPath d U)
      (stripD (localPath d U) p) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p)
    (hend : ∀ t, endTime t → ∀ z ∈ D, ContDiffAt ℝ ∞ (fun w => localPath d U (t,w)) z)
    {F : ℕ → StripPoint n → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (F j))
    (ha : LocalApproximation (Ω d) (localPath d U) D F) :
    ∃ V, ApproxOn Ω U (d.param '' D) V := by
  obtain ⟨k,hk⟩ := d.inverse
  refine ⟨fun j t y => F j (t,k y),?_,?_⟩
  · intro j c p hp hy
    have hg := (change_patch c d k hk hp (image_mono hd hy)).1
    exact (hs j).contDiffAt.comp p (StripPull.smooth_lift (p := p) (hg.restrict_scalars ℝ))
  intro c K hK hc hm
  let g := k ∘ c.param
  have hg (z) (hz : z ∈ K) : ContDiffAt ℂ ∞ g z ∧ ∀ᶠ x in 𝓝 z, c.param x = d.param (g x) :=
    change_patch c d k hk (hc hz) (image_mono hd (hm hz))
  have hG : MapsTo g K D := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hm hz
    rwa [show g z = w by rw [show g z = k (c.param z) from rfl,← he,(hk _ (hd hw)).1]]
  have hB (z) (hz : z ∈ K) :=
    hΩ.2 c d z g (hc hz) (hd (hG hz)) ((hg z hz).1.differentiableAt (by simp)) (hg z hz).2
  have hi (z) (hz : z ∈ K) : ∃ l : Coord n → Coord n, ContDiffAt ℂ ∞ l (g z) ∧
      l (g z) = z ∧ ∀ᶠ y in 𝓝 (g z), g (l y) = y := by
    obtain ⟨r,hr⟩ := c.inverse
    have he : c.param z = d.param (g z) := (hg z hz).2.self_of_nhds
    obtain ⟨h₁,h₂⟩ := change_patch d c r hr (hd (hG hz)) ⟨z,hc hz,he⟩
    refine ⟨r ∘ d.param,h₁,by rw [Function.comp_apply,← he,(hr _ (hc hz)).1],?_⟩
    filter_upwards [h₂,d.openDom.mem_nhds (hd (hG hz))] with y hy hy'
    change k (c.param (r (d.param y))) = y
    rw [← hy,(hk _ hy').1]
  refine (ha.pull hK (fun z hz => (hg z hz).1) hG hB hi hdf hD hend).congr ?_
    (fun _ _ _ => EventuallyEq.rfl)
  intro p hp
  filter_upwards [(continuousAt_snd (p := p)).eventually (hg p.2 hp).2] with q hq
  change U q.1 (d.param (g q.2)) = U q.1 (c.param q.2)
  rw [hq]

theorem local_to_global [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] (hΩ : Kahler Ω)
    (h : ∀ (d : Patch n Y) (x : Coord n) (r : ℝ), 0 < r → closedBall x r ⊆ d.dom →
      let f := localPath d U
      let D := ball x (r/2)
      (∀ p ∈ Icc (0:ℝ) 1 ×ˢ D,
        HasFDerivWithinAt f (stripD f p) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p) ∧
      (∀ t, endTime t → ∀ z ∈ D, ContDiffAt ℝ ∞ (fun w => f (t,w)) z) ∧
      ∃ F, (∀ j, ContDiff ℝ ∞ (F j)) ∧ LocalApproximation (Ω d) f D F) :
    ∃ V : ℕ → ℝ → Y → ℝ, (∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (V j)) p) ∧
      ∀ (c : Patch n Y) (K : Set (Coord n)), IsCompact K → K ⊆ c.dom →
        LocalApproximation (Ω c) (localPath c U) K (fun j => localPath c (V j)) := by
  have ho : ∀ y : Y, ∃ O V, IsOpen O ∧ y ∈ O ∧ ApproxOn Ω U O V := by
    intro y
    obtain ⟨d,x,hx,rfl⟩ := patchCover (n := n) y
    obtain ⟨r,hr,hd⟩ := nhds_basis_closedBall.mem_iff.mp (d.openDom.mem_nhds hx)
    have hm : ball x (r/2) ⊆ d.dom :=
      (ball_subset_ball (half_lt_self hr).le).trans (ball_subset_closedBall.trans hd)
    obtain ⟨hdf,hend,F,hs,ha⟩ := h d x r hr hd
    obtain ⟨V,hV⟩ := patch_approx hΩ d isOpen_ball hm hdf hend hs ha
    exact ⟨_,V,RoofPartition.open_image d _ isOpen_ball hm,
      ⟨x,mem_ball_self (half_pos hr),rfl⟩,hV⟩
  obtain ⟨V,hV⟩ := assemble ho
  exact ⟨V,fun j c p hp => hV.smooth j c p hp (mem_univ _),
    fun c K hK hd => hV.approx c K hK hd (fun _ _ => mem_univ _)⟩

end StripSum
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
