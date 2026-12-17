import ComplexFiberBundle.Geometry.DolbeaultOperators.CanonicalDbarMatrix
import ComplexFiberBundle.Cohomology.Dolbeault.SecondDolbeaultPullback

/-! # Gluing the geometric Dolbeault differential on one-forms -/

noncomputable section

open TopologicalSpace Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local notation "Amb" => Ambient (E := E) (B := B) f
local notation "hf" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

local notation "P" => verticalForms (E := E) (B := B) (f := f) k.smoothHomForms
local notation "Coeff" => TangentSequence.Coefficient (E := E) (B := B) f
local notation "Ω" => TangentForms.Omega01 (E := E) (B := B) f
local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "W" => (B →L[ℂ] B × V)


local notation "Ω₂" => TangentForms.Omega02 (E := E) (B := B) f

/-- Antisymmetrized derivatives in the ambient Hom frame. -/
def exteriorMatrix (O : Opens X) (r : Section k.smoothOneForms O) (i : ι) (z u v : B × V) : W :=
  LocalDolbeault.dbarOne (fun y w => k.oneFormMatrix O r.val i y w) z u v

private theorem matrixEval_smooth (O : Opens X) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) (w : B × V) :
    ContDiffAt ℝ ∞ (fun z => k.oneFormMatrix O r.val i z w) (k.chart i x.val) :=
  (k.contDiffAt_oneFormMatrix O r i x hi).clm_apply contDiffAt_const

theorem exteriorMatrix_vertical (O : Opens X) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) (u v : B × V) (b : B) :
    ((k.exteriorMatrix O r i (k.chart i x.val) u v) b).1 = 0 := by
  let L := (ContinuousLinearMap.fst ℂ B V).comp (ContinuousLinearMap.apply ℂ (B × V) b)
  have hz (w : B × V) : L ∘ (fun z => k.oneFormMatrix O r.val i z w) = 0 :=
    funext (fun z => k.oneFormMatrix_vertical O r.val i z w b)
  have h (w t : B × V) : L (LocalDolbeault.dbar (fun z => k.oneFormMatrix O r.val i z w)
      (k.chart i x.val) t) = 0 := by
    have eq := LocalDolbeault.dbar_holomorphic_comp (f := fun z => k.oneFormMatrix O r.val i z w)
      L.differentiableAt ((k.matrixEval_smooth O r i x hi w).differentiableAt (by simp)) t
    rw [hz, L.fderiv] at eq
    refine eq.symm.trans ?_
    change LocalDolbeault.dbar (fun _ : B × V => (0 : B)) (k.chart i x.val) t = 0
    rw [LocalDolbeault.dbar_eq_zero_of_differentiableAt (differentiableAt_const (0 : B))]
    rfl
  change L (_ - _) = 0
  rw [map_sub, h, h, sub_self]

/-- The transition map is twice continuously complex differentiable near a
point of the overlap. -/
theorem contDiffAt_chartChange (hinv : k.InverseHolomorphic) (i j : ι) (x : U.U i)
    (hj : x.val ∈ U.U j) :
    ContDiffAt ℂ 2 ((k.chart j) ∘ (k.chart i).symm) (k.chart i x.val) := by
  letI : CompleteSpace B := FiniteDimensional.complete ℂ B
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  let e := k.chart i
  let g := (k.chart j) ∘ e.symm
  have hx : x.val ∈ e.source := (k.source i).symm ▸ x.property
  have hd : ∀ᶠ z in 𝓝 (e x.val), DifferentiableAt ℂ g z := by
    filter_upwards [k.eventually_inverse_mem (U.U j) i hj x.property,
      e.open_target.mem_nhds (e.map_source hx)] with z hzj hzt
    have hzi : e.symm z ∈ U.U i := by
      change e.symm z ∈ ((U.U i : Opens X) : Set X)
      rw [← k.source i]
      exact e.map_target hzt
    have h := (k.transition_derivative hinv i j ⟨e.symm z,hzi⟩ hzj).differentiableAt
    change DifferentiableAt ℂ g (e (e.symm z)) at h
    rwa [e.right_inv hzt] at h
  obtain ⟨s, hs, hopen, hx'⟩ := mem_nhds_iff.mp hd
  have hreg := MultiComplexRegularity.differentiableOn_contDiffOn_complex hopen
    (fun z hz => (hs hz).differentiableWithinAt)
  exact ((hreg _ hx').contDiffAt (hopen.mem_nhds hx')).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

theorem exteriorMatrix_overlap (hinv : k.InverseHolomorphic) (O : Opens X)
    (r : Section k.smoothOneForms O) (i j : ι) (x : O) (hi : x.val ∈ U.U i)
    (hj : x.val ∈ U.U j) (u v : E) :
    k.exteriorMatrix O r j (k.chart j x.val) (k.totalD j ⟨x.val,hj⟩ u) (k.totalD j ⟨x.val,hj⟩ v) =
      k.matrixTransition i j (k.chart i x.val)
        (k.exteriorMatrix O r i (k.chart i x.val) (k.totalD i ⟨x.val,hi⟩ u) (k.totalD i ⟨x.val,hi⟩ v)) := by
  let y : U.U i := ⟨x.val,hi⟩
  let g := (k.chart j) ∘ (k.chart i).symm
  let p := k.chart i x.val
  have hx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  have ht : g p = k.chart j x.val := by simp [g, p, (k.chart i).left_inv hx]
  have hB : DifferentiableAt ℝ (k.oneFormMatrix O r.val j) (g p) :=
    ht.symm ▸ (k.contDiffAt_oneFormMatrix O r j x hj).differentiableAt (by simp)
  have hA := (k.contDiffAt_oneFormMatrix O r i x hi).differentiableAt (by simp)
  have eq := LocalDolbeault.dbarOne_covariant (g := g) (x := p)
    (k.contDiffAt_chartChange hinv i j y hj) hB hA
    (k.differentiableAt_matrixTransition hinv (k.homFrameTransitions hinv) i j y hj)
    (k.oneFormMatrix_overlap hinv r.val i j x hi hj) (k.totalD i y u) (k.totalD i y v)
  have dT : fderiv ℂ g p = (k.totalD j ⟨x.val,hj⟩).toContinuousLinearMap.comp
      (k.totalD i y).symm.toContinuousLinearMap := (k.transition_derivative hinv i j y hj).fderiv
  rw [ht, dT] at eq
  simpa only [exteriorMatrix, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using eq

/-- The local alternating two-form in the actual tangent and coefficient fibers. -/
def chartExterior (O : Opens X) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) : Ω₂ x.val := by
  let y : U.U i := ⟨x.val,hi⟩
  let A (z : B × V) : TangentForms.AntiOne (B × V) W :=
    { toFun := k.oneFormMatrix O r.val i z
      map_add' := (k.oneFormMatrix O r.val i z).map_add
      map_smul' := k.oneFormMatrix_smul O r.val i z }
  let J := LocalDolbeault.dbarOneForm A (k.chart i x.val)
    (fun w => (k.matrixEval_smooth O r i x hi w).differentiableAt (by simp))
  let T := (k.totalD i y).toLinearEquiv.toLinearMap
  let R := k.unpackMatrix i y
  let M : TangentForms.AntiOne E (TangentForms.AntiOne E (Coeff x.val)) :=
    { toFun u := R.comp ((J.val (T u)).comp T)
      map_add' u v := by ext w : 1; simp [map_add]
      map_smul' c u := by ext w : 1; simp [LinearMap.map_smulₛₗ] }
  exact ⟨M,fun u => (congrArg R (J.property (T u))).trans R.map_zero⟩

theorem chartExterior_apply (O : Opens X) (r : Section k.smoothOneForms O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) (u v : E) :
    (k.chartExterior O r i x hi).val u v = k.unpackMatrix i ⟨x.val,hi⟩
      (k.exteriorMatrix O r i (k.chart i x.val) (k.totalD i ⟨x.val,hi⟩ u) (k.totalD i ⟨x.val,hi⟩ v)) := rfl

/-- The alternating tensors on any two adapted charts agree on their overlap. -/
theorem chartExterior_overlap (hinv : k.InverseHolomorphic) (O : Opens X)
    (r : Section k.smoothOneForms O) (i j : ι) (x : O) (hi : x.val ∈ U.U i)
    (hj : x.val ∈ U.U j) : k.chartExterior O r i x hi = k.chartExterior O r j x hj := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  let y : U.U i := ⟨x.val,hi⟩
  let z : U.U j := ⟨x.val,hj⟩
  let Li := k.exteriorMatrix O r i (k.chart i x.val) (k.totalD i y u) (k.totalD i y v)
  let Lj := k.exteriorMatrix O r j (k.chart j x.val) (k.totalD j z u) (k.totalD j z v)
  have packi := k.pack_unpack i y Li (k.exteriorMatrix_vertical O r i x hi _ _)
  have packj := k.pack_unpack j z Lj (k.exteriorMatrix_vertical O r j x hj _ _)
  have h : Lj = k.matrixTransition i j (k.chart i x.val) Li :=
    k.exteriorMatrix_overlap hinv O r i j x hi hj u v
  rw [k.matrixTransition_at i j y hj, ← packi, LinearEquiv.symm_apply_apply, ← packj] at h
  have equal := ((hf).coord j z).injective h.symm
  apply LinearMap.ext
  intro b
  exact Subtype.ext (congrArg (fun l : Amb x.val => l b) equal)

/-- The differential of a one-form as a global section of the degree-two tensor bundle. -/
def exteriorRaw (O : Opens X) (r : Section k.smoothOneForms O) : Raw Ω₂ O :=
  fun x => k.chartExterior O r (U.covers x.val).choose x (U.covers x.val).choose_spec

theorem exteriorRaw_chart (hinv : k.InverseHolomorphic) (O : Opens X)
    (r : Section k.smoothOneForms O) (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    k.exteriorRaw O r x = k.chartExterior O r i x hi :=
  k.chartExterior_overlap hinv O r _ i x _ hi

theorem exteriorRaw_matrix (hinv : k.InverseHolomorphic) (O : Opens X)
    (r : Section k.smoothOneForms O) (i : ι) (x : O) (hi : x.val ∈ U.U i) (u v : B × V) :
    k.packCoeff i ⟨x.val,hi⟩ ((k.exteriorRaw O r x).val ((k.totalD i ⟨x.val,hi⟩).symm u)
      ((k.totalD i ⟨x.val,hi⟩).symm v)) = k.exteriorMatrix O r i (k.chart i x.val) u v := by
  rw [k.exteriorRaw_chart hinv O r i x hi, k.chartExterior_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact k.pack_unpack i ⟨x.val,hi⟩ _ (k.exteriorMatrix_vertical O r i x hi u v)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
