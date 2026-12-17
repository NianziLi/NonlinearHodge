import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingOrbitVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRelativeHiggs
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P S E G ι : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {U : Set B}
    {K : ι → B × E → B →L[ℝ] E}
    {J : ι → B × E → E →L[ℝ] E} {Φ : ι → B × E → E →L[ℝ] Z}
    {b : B}


def fixedTensorAt (J : ι → B × E → E →L[ℝ] E) (Φ : ι → B × E → E →L[ℝ] Z) (b : B) :
    FixedTensor ι E Z := ⟨fun i x => J i (b,x),fun i x => Φ i (b,x)⟩

def constJ (p : FixedTensor ι E Z) (i : ι) (x : ℂ × E) := p.J i x.2
def constΦ (p : FixedTensor ι E Z) (i : ι) (x : ℂ × E) := p.Φ i x.2

def fixedOrbit (A : Atlas P E S G ι) (p : FixedTensor ι E Z) :
    fields A →ₗ[ℝ] Values A Z :=
  orbitMap A (constJ p) (constΦ p) 0

def fixedI (A : Atlas P E S G ι) (p : FixedTensor ι E Z) :
    Values A Z →ₗ[ℝ] Values A Z :=
  I A (constJ p) 0

theorem fiberDerivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : B × E → Y} {x : E} (hf : DifferentiableAt ℝ f (b,x)) (u : E) :
    fderiv ℝ (fun y : ℂ × E => f (b,y.2)) (0,x) (0,u) = fderiv ℝ f (b,x) (0,u) := by
  have hd : HasFDerivAt (fun y : ℂ × E => (b,y.2))
      ((0 : ℂ × E →L[ℝ] B).prod (ContinuousLinearMap.snd ℝ ℂ E)) (0,x) :=
    (hasFDerivAt_const b (0,x)).prodMk (ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt
  have he := (hf.hasFDerivAt.comp (f := fun y : ℂ × E => (b,y.2)) (0,x) hd).fderiv
  exact DFunLike.congr_fun he (0,u)

theorem fixedOrbit_eq (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U) :
    fixedOrbit A (fixedTensorAt J Φ b) = orbitMap A J Φ b := by
  apply LinearMap.ext
  intro X
  funext i x u
  have hs := h.smooth b hb i x.val x.property
  have hj := fiberDerivative (hs.2.1.differentiableAt (by simp)) (X.val i x.val)
  have hp := fiberDerivative (hs.2.2.differentiableAt (by simp)) (X.val i x.val)
  change infinitesimalPair (fun q : ℂ × E => J i (b,q.2)) (fun q => Φ i (b,q.2))
    0 x.val (X.val i) u = infinitesimalPair (J i) (Φ i) b x.val (X.val i) u
  simp only [infinitesimalPair,hj,hp]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TensorJet
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}
    {m : ℕ} {U : Set (Coord m)}
    {J : ι → Coord m × E → E →L[ℝ] E} {Φ : ι → Coord m × E → E →L[ℝ] Z}


abbrev Joint (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Atlas P E S G ι) (c : B → α → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) :=
  Space F (fun _ => A) c H e

/-- A real smooth family in the fixed smooth bundle with its projected
classes. The test uses real derivatives on even-dimensional parameter spaces. -/
structure Lift (U : Set (Coord m)) (q : Coord m → Joint F A c H e)
    (J : ι → Coord m × E → E →L[ℝ] E) (Φ : ι → Coord m × E → E →L[ℝ] Z) : Prop where
  op : IsOpen U
  smooth : ∀ b ∈ U, ∀ i x, x ∈ (A.c i).target →
    ContDiffAt ℝ ∞ (J i) (b,x) ∧ ContDiffAt ℝ ∞ (Φ i) (b,x)
  represents : ∀ b ∈ U, ∃ p : Subtype (stablePair A (c (q b).1) H e F),
    Quot.mk _ p = (q b).2.val ∧ gaugeIso A (fixedTensorAt J Φ b) p.val

def Open (W : Set (Joint F A c H e)) : Prop :=
  ∀ (m : ℕ) U (q : Coord m → Joint F A c H e) J Φ,
    Lift U q J Φ → IsOpen (U ∩ q ⁻¹' W)

/-- A first-order test on the real quotient. The comparison of velocities
is pointwise modulo infinitesimal bundle automorphisms. -/
def ComplexFunction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (W : Set (Joint F A c H e)) (f : Joint F A c H e → Y) : Prop :=
  Open W ∧ ∀ (m : ℕ) U (q : Coord m → Joint F A c H e) J Φ,
    Lift U q J Φ → ∀ b ∈ U, q b ∈ W →
      DifferentiableAt ℝ (f ∘ q) b ∧ ∀ v w : Coord m,
        fixedI A (fixedTensorAt J Φ b) (speed A J Φ b v) - speed A J Φ b w ∈
          LinearMap.range (fixedOrbit A (fixedTensorAt J Φ b)) →
        fderiv ℝ (f ∘ q) b w = Complex.I • fderiv ℝ (f ∘ q) b v

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem complexD {g : Coord m → Y} {b : Coord m}
    (h : DifferentiableAt ℝ g b)
    (e : ∀ v, fderiv ℝ g b (Complex.I • v) = Complex.I • fderiv ℝ g b v) :
    DifferentiableAt ℂ g b := by
  let L : Coord m →L[ℂ] Y := {
    toFun := fderiv ℝ g b
    map_add' := map_add _
    map_smul' := by
      intro z v
      change fderiv ℝ g b (z • v) = z • fderiv ℝ g b v
      have coe (r : ℝ) (x : Coord m) : (r : ℂ) • x = r • x :=
        IsScalarTower.algebraMap_smul ℂ r x
      have coe' (r : ℝ) (x : Y) : (r : ℂ) • x = r • x :=
        IsScalarTower.algebraMap_smul ℂ r x
      rw [← Complex.re_add_im z,add_smul,add_smul,mul_smul,mul_smul,
        coe,coe,coe',coe',map_add,map_smul,map_smul,e]
    cont := (fderiv ℝ g b).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) h.hasFDerivAt rfl).differentiableAt

theorem Lift.differentiableAt [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S]
    {q : Coord m → Joint F A c H e} (hl : Lift U q J Φ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K : ι → Coord m × E → Coord m →L[ℝ] E}
    (hp : HolomorphicPair A V U K J Φ)
    {W : Set (Joint F A c H e)} {f : Joint F A c H e → Y}
    (hf : ComplexFunction W f) {b : Coord m} (hb : b ∈ U) (hw : q b ∈ W) :
    DifferentiableAt ℂ (f ∘ q) b := by
  obtain ⟨hd,he⟩ := hf.2 m U q J Φ hl b hb hw
  apply complexD hd
  intro v
  apply he
  rw [fixedOrbit_eq hp hb]
  exact ⟨_,defect_eq hp hb v⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
