import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedDbar

/-! # Gluing the local degree-zero Dolbeault operators -/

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

private def matrixOf (O : Opens X) (s : Section P O) (i : ι) :=
  k.ambientMatrix O (toAmbient (E := E) (B := B) (f := f) O s.val) i

omit [FiniteDimensional ℂ V] in
private theorem matrixOf_add (O : Opens X) (s t : Section P O) (i : ι) :
    k.matrixOf O (s + t) i = k.matrixOf O s i + k.matrixOf O t i := by
  classical
  funext z
  simp only [matrixOf, ambientMatrix, Pi.add_apply]
  split
  · simp only [Submodule.coe_add, map_add, Pi.add_apply]
  · simp

omit [FiniteDimensional ℂ V] in
private theorem matrixOf_smul (O : Opens X) (s : Section P O) (i : ι) (c : ℂ) :
    k.matrixOf O (c • s) i = c • k.matrixOf O s i := by
  classical
  funext z
  simp only [matrixOf, ambientMatrix, Pi.smul_apply]
  split
  · simp only [SetLike.val_smul, map_smul, Pi.smul_apply]
  · simp

omit [FiniteDimensional ℂ V] in
theorem localDbar_add (O : Opens X) (s t : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    k.localDbar O (s + t) i x hi = k.localDbar O s i x hi + k.localDbar O t i x hi := by
  apply LinearMap.ext
  intro w
  let y : U.U i := ⟨x.val,hi⟩
  let v := k.totalD i y w
  let p := k.chart i x.val
  have hs : DifferentiableAt ℝ (k.matrixOf O s i) p := (s.property i x hi).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (k.matrixOf O t i) p := (t.property i x hi).differentiableAt (by simp)
  change k.unpackMatrix i y (LocalDolbeault.dbar (k.matrixOf O (s+t) i) p v) = _
  rw [k.matrixOf_add, LocalDolbeault.dbar, fderiv_add hs ht]
  change _ = k.unpackMatrix i y (LocalDolbeault.antiPart (fderiv ℝ (k.matrixOf O s i) p) v) +
    k.unpackMatrix i y (LocalDolbeault.antiPart (fderiv ℝ (k.matrixOf O t i) p) v)
  simp only [LocalDolbeault.antiPart_apply, ContinuousLinearMap.add_apply, smul_add, map_add]
  abel

omit [FiniteDimensional ℂ V] in
theorem localDbar_smul (O : Opens X) (s : Section P O) (c : ℂ) (i : ι) (x : O)
    (hi : x.val ∈ U.U i) :
    k.localDbar O (c • s) i x hi = c • k.localDbar O s i x hi := by
  apply LinearMap.ext
  intro w
  let y : U.U i := ⟨x.val,hi⟩
  let v := k.totalD i y w
  let p := k.chart i x.val
  have hs : DifferentiableAt ℝ (k.matrixOf O s i) p := (s.property i x hi).differentiableAt (by simp)
  change k.unpackMatrix i y (LocalDolbeault.dbar (k.matrixOf O (c • s) i) p v) = _
  rw [k.matrixOf_smul, LocalDolbeault.dbar, fderiv_const_smul hs c]
  change _ = c • k.unpackMatrix i y (LocalDolbeault.antiPart (fderiv ℝ (k.matrixOf O s i) p) v)
  rw [← map_smul]
  congr 1
  simp only [LocalDolbeault.antiPart_apply, ContinuousLinearMap.smul_apply, smul_add,
    smul_comm c Complex.I, smul_comm c ((2 : ℂ)⁻¹)]

/-- Any form represented by the local differential in every adapted chart
has smooth scalar coefficient functions in all of those charts. -/
theorem smooth_of_localDbar (hinv : k.InverseHolomorphic) (O : Opens X) (s : Section P O) (r : Raw Ω O)
    (hr : ∀ (i : ι) (x : O) (hi : x.val ∈ U.U i), r x = k.localDbar O s i x hi) :
    r ∈ k.smoothOneForms.regular O := by
  classical
  intro i x hi a v
  let p := k.chart i x.val
  let L := (k.tests hinv).component i a
  let g := coefficient (k.tests hinv) (hf) O s i a
  have hs : ContDiffAt ℝ ∞ (k.matrixOf O s i) p := s.property i x hi
  have hg : ContDiffAt ℝ ∞ g p := by
    change ContDiffAt ℝ ∞ (coefficient (k.tests hinv) (hf) O s i a) p
    rw [← component_coordinateMatrix]
    exact (L.restrictScalars ℝ).contDiff.contDiffAt.comp _ hs
  have hd : ContDiffAt ℝ ∞ (fun z => LocalDolbeault.dbar g z v) p := by
    have hD := hg.fderiv_right (m := ∞) (by simp)
    change ContDiffAt ℝ ∞ (fun z => (2 : ℂ)⁻¹ •
      ((fderiv ℝ g z) v + Complex.I • (fderiv ℝ g z) (Complex.I • v))) p
    exact ((hD.clm_apply contDiffAt_const).add
      ((hD.clm_apply contDiffAt_const).const_smul Complex.I)).const_smul _
  apply hd.congr_of_eventuallyEq
  have hx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  filter_upwards [k.eventually_inverse_mem O i x.property hi, k.eventually_inverse_mem (U.U i) i hi hi,
    (k.chart i).open_target.mem_nhds ((k.chart i).map_source hx)] with z hO hU ht
  let y : O := ⟨(k.chart i).symm z,hO⟩
  have h := k.localDbar_component hinv O s i y hU a v
  change (if h : _ ∈ O ∧ _ ∈ U.U i then _ else _) = _
  rw [dif_pos (And.intro hO hU)]
  change k.frames.form i ⟨y.val,hU⟩ a v (r y) = _
  rw [hr i y hU, h]
  rw [show k.chart i y.val = z from (k.chart i).right_inv ht]

/-- Agreement of the chartwise tensors on the actual overlaps. -/
def DbarOverlap : Prop :=
  ∀ (O : Opens X) (s : Section P O) (i j : ι) (x : O)
    (hi : x.val ∈ U.U i) (hj : x.val ∈ U.U j),
    k.localDbar O s i x hi = k.localDbar O s j x hj

def gluedDbarRaw (O : Opens X) (s : Section P O) (x : O) : Ω x.val :=
  k.localDbar O s (U.covers x.val).choose x (U.covers x.val).choose_spec

omit [FiniteDimensional ℂ V] in
theorem gluedDbarRaw_chart (h : k.DbarOverlap) (O : Opens X) (s : Section P O) (i : ι)
    (x : O) (hi : x.val ∈ U.U i) : k.gluedDbarRaw O s x = k.localDbar O s i x hi :=
  h O s _ _ x _ _

/-- Global degree-zero differential, constructed from the Fréchet derivative. -/
def dbarZero (hinv : k.InverseHolomorphic) (h : k.DbarOverlap) (O : Opens X) :
    Section P O →ₗ[ℂ] Section k.smoothOneForms O where
  toFun s := ⟨k.gluedDbarRaw O s, k.smooth_of_localDbar hinv O s _ (k.gluedDbarRaw_chart h O s)⟩
  map_add' s t := Subtype.ext (funext (fun x => k.localDbar_add O s t _ x _))
  map_smul' c s := Subtype.ext (funext (fun x => k.localDbar_smul O s c _ x _))

theorem dbarZero_restrict (hinv : k.InverseHolomorphic) (h : k.DbarOverlap) {O J : Opens X}
    (j : J ≤ O) (s : Section P O) :
    restrict k.smoothOneForms j (k.dbarZero hinv h O s) =
      k.dbarZero hinv h J (restrict P j s) :=
  Subtype.ext (funext (fun x => (k.localDbar_restrict j s _ x _).symm))

theorem dbarZero_coordinate (hinv : k.InverseHolomorphic) (h : k.DbarOverlap)
    (O : Opens X) (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i)
    (a : B × Module.Dual ℂ V) (v : B × V) :
    (k.tests hinv).test i ⟨x.val,hi⟩ a v ((k.dbarZero hinv h O s).val x) =
      LocalDolbeault.dbar (coefficient (k.tests hinv) (hf) O s i a) (k.chart i x.val) v := by
  change k.frames.form i ⟨x.val,hi⟩ a v (k.gluedDbarRaw O s x) = _
  rw [k.gluedDbarRaw_chart h O s i x hi]
  exact k.localDbar_component hinv O s i x hi a v

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
