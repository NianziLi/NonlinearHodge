import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinRepresentedOrbitGerm
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinTransportCompactness
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Local transporter control for determinant-one representations -/

noncomputable section

open Filter Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

/-- Subsequential compactness of transporters with both endpoints
converging to the base point gives control by any open neighborhood
of its stabilizer. -/
theorem exists_transporter_neighborhood_of_sequences
    {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [FirstCountableTopology X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (x : X)
    (extract : ∀ (a : ℕ → G) (y : ℕ → X),
      Tendsto y atTop (𝓝 x) → Tendsto (fun n => a n • y n) atTop (𝓝 x) →
        ∃ b : G, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 b))
    {W : Set G} (openW : IsOpen W) (stab : ∀ b : G, b • x = x → b ∈ W) :
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ z ∈ N, ∀ a : G, a • y = z → a ∈ W := by
  let bad : Set (X × X) := {p | ∃ a : G, a ∉ W ∧ a • p.1 = p.2}
  have outside : (x,x) ∉ closure bad := by
    intro hx
    obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp hx
    choose a ha eq using hu
    have first := continuous_fst.continuousAt.tendsto.comp lim
    have second := continuous_snd.continuousAt.tendsto.comp lim
    have limAction : Tendsto (fun n => a n • (u n).1) atTop (𝓝 x) :=
      second.congr (fun n => (eq n).symm)
    obtain ⟨b,φ,mono,near⟩ := extract a (fun n => (u n).1) first limAction
    have fixed : b • x = x :=
      tendsto_nhds_unique (near.smul (first.comp mono.tendsto_atTop)) (limAction.comp mono.tendsto_atTop)
    have memW : ∀ᶠ n in atTop, a (φ n) ∈ W := near.eventually (openW.mem_nhds (stab b fixed))
    exact (memW.exists).elim fun n hn => ha (φ n) hn
  obtain ⟨U,V,hU,hxU,hV,hxV,subuv⟩ := mem_nhds_prod_iff'.1 (isOpen_compl_iff.2 isClosed_closure
    |>.mem_nhds (show (x,x) ∈ (closure bad)ᶜ from outside))
  refine ⟨U ∩ V,hU.inter hV,⟨hxU,hxV⟩,fun y hy z hz a h => ?_⟩
  by_contra hm
  exact (subuv (show (y,z) ∈ U ×ˢ V from ⟨hy.1,hz.2⟩)) (subset_closure ⟨a,hm,h⟩)

end NonlinearHodge.PaperGeometry.HitchinSlice

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [FiniteDimensional ℂ A]
  {g : ℕ} {H : Subgroup Aˣ}

private def tupleEntries (z : RepresentedSurface g H) (j : Fin g × Bool) : A :=
  (z.val j).val

omit [NormedAlgebra ℂ A] [CompleteSpace A] [FiniteDimensional ℂ A] in
private theorem continuous_tupleEntries : Continuous (tupleEntries (g := g) (H := H)) := by
  apply continuous_pi
  intro j
  exact Units.continuous_val.comp (continuous_subtype_val.comp
    ((continuous_apply j).comp continuous_subtype_val))

private def intertwiner (y z : Fin g × Bool → A) : A →L[ℂ] (Fin g × Bool → A) :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.mul ℂ A).flip (y j) - (ContinuousLinearMap.mul ℂ A) (z j)

omit [CompleteSpace A] [FiniteDimensional ℂ A] in
private theorem continuous_intertwiner :
    Continuous (fun p : (Fin g × Bool → A) × (Fin g × Bool → A) => intertwiner p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  unfold ContinuousAt
  apply (tendsto_iff_norm_sub_tendsto_zero (E := A →L[ℂ] (Fin g × Bool → A))).2
  have small : Tendsto (fun q : (Fin g × Bool → A) × (Fin g × Bool → A) =>
      ‖q.1 - p.1‖ + ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    have f : Continuous (fun q : (Fin g × Bool → A) × (Fin g × Bool → A) => q.1 - p.1) :=
      continuous_fst.sub continuous_const
    have h : Continuous (fun q : (Fin g × Bool → A) × (Fin g × Bool → A) => q.2 - p.2) :=
      continuous_snd.sub continuous_const
    simpa only [Pi.add_apply, sub_self,norm_zero,zero_add] using! (f.norm.add h.norm).tendsto p
  refine squeeze_zero (fun q => norm_nonneg (intertwiner q.1 q.2 - intertwiner p.1 p.2)) (fun q => ?_) small
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro a
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _))).2
  intro j
  change ‖(a * q.1 j - q.2 j * a) - (a * p.1 j - p.2 j * a)‖ ≤ _
  have eq : (a * q.1 j - q.2 j * a) - (a * p.1 j - p.2 j * a) =
      a * (q.1 - p.1) j - (q.2 - p.2) j * a := by
    simp only [Pi.sub_apply,mul_sub,sub_mul]
    abel
  rw [eq]
  calc
    _ ≤ ‖a * (q.1 - p.1) j‖ + ‖(q.2 - p.2) j * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖(q.1 - p.1) j‖ + ‖(q.2 - p.2) j‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖a‖ * ‖q.1 - p.1‖ + ‖q.2 - p.2‖ * ‖a‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace A] [FiniteDimensional ℂ A] in
private theorem intertwiner_apply (y z : Fin g × Bool → A) (a : A) (j : Fin g × Bool) :
    intertwiner y z a j = a * y j - z j * a := rfl

private theorem extractKernelSequence {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (F : A →L[ℂ] Y) (Fseq : ℕ → A →L[ℂ] Y) (Flim : Tendsto Fseq atTop (𝓝 F))
    (a : ℕ → H) (ev : A →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : Continuous ev)
    (detOne : Set.range (fun a : H => (a.val : A)) = {a | (ev a).det = 1})
    (valid : ∀ b, F b = 0 → b ≠ 0 → (ev b).det ≠ 0)
    (compat : ∀ n, Fseq n ((a n).val : A) = 0)
    (det : ∀ n, (ev ((a n).val : A)).det = 1) :
    ∃ b : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 b) := by
  let entry : H → A := fun b => b.val
  let J : A →L[ℂ] A := ContinuousLinearMap.id ℂ A
  have compact : IsCompactOperator J := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact
      J.toLinearMap (r := 1) zero_lt_one).2
    letI : ProperSpace A := FiniteDimensional.proper ℂ A
    exact ⟨Metric.closedBall 0 1,isCompact_closedBall _ _,by simp [J]⟩
  obtain ⟨u,_,hu,φ,mono,limit⟩ := HitchinSlice.exists_determinant_one_limit ()
    F J compact (C := 1) (by intro b; simp [J])
    (fun _ => ev) (fun _ => continuous_ev) valid Fseq Flim (entry ∘ a) compat (fun _ => det)
  have hmem : u ∈ Set.range entry := by
    rw [detOne]
    exact hu ()
  obtain ⟨b,rfl⟩ := hmem
  refine ⟨b,φ,mono,?_⟩
  refine tendsto_subtype_rng.2 ?_
  exact Units.isOpenEmbedding_val.tendsto_nhds_iff.mpr limit

private theorem extractRepresentedTransporters
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : RepresentedSurface g H)
    (ev : A →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : Continuous ev)
    (detOne : Set.range (fun a : H => (a.val : A)) = {a | (ev a).det = 1})
    (stable : ∀ a : A, (∀ j, a * ((x.val j).val : A) = ((x.val j).val : A) * a) → a ≠ 0 →
      (ev a).det ≠ 0)
    (a : ℕ → H) (y : ℕ → RepresentedSurface g H)
    (yNear : Tendsto y atTop (𝓝 x))
    (zNear : Tendsto (fun n => a n • y n) atTop (𝓝 x)) :
    ∃ b : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 b) := by
  let z : ℕ → RepresentedSurface g H := fun n => a n • y n
  let entry : H → A := fun b => b.val
  let F := intertwiner (tupleEntries x) (tupleEntries x)
  let Fseq : ℕ → A →L[ℂ] (Fin g × Bool → A) :=
    fun n => intertwiner (tupleEntries (y n)) (tupleEntries (z n))
  have Flim : Tendsto Fseq atTop (𝓝 F) := by
    have h := continuous_intertwiner.continuousAt.tendsto.comp
      ((continuous_tupleEntries.continuousAt.tendsto.comp yNear).prodMk_nhds
        (continuous_tupleEntries.continuousAt.tendsto.comp zNear))
    simpa only [Fseq,F,z,Function.comp_def] using h
  have compat (n : ℕ) : Fseq n (entry (a n)) = 0 := by
    funext j
    simp only [Fseq, intertwiner_apply, Pi.zero_apply]
    have eq : tupleEntries (z n) j = entry (a n) * tupleEntries (y n) j * (↑(a n).val⁻¹ : A) := rfl
    rw [eq,mul_assoc (entry (a n) * tupleEntries (y n) j)]
    unfold entry
    rw [← Units.val_mul,
      inv_mul_cancel,Units.val_one,mul_one,sub_self]
  have det (n : ℕ) : (ev (entry (a n))).det = 1 := by
    have h : entry (a n) ∈ Set.range entry := ⟨a n,rfl⟩
    rw [detOne] at h
    exact h
  have valid (a : A) (ha : F a = 0) (nz : a ≠ 0) : (ev a).det ≠ 0 := by
    apply stable a _ nz
    intro j
    have h := congrFun ha j
    simp only [F, intertwiner_apply, Pi.zero_apply, sub_eq_zero] at h
    exact h
  exact extractKernelSequence F Fseq Flim a ev continuous_ev detOne valid compat det

/-- For a determinant-one represented group, sequential compactness
near a base representation reduces to invertibility of its nonzero
limiting intertwiners. The evaluation and determinant conditions
specify the represented group inside the ambient algebra. -/
theorem representedSurface_exists_transporter_neighborhood_of_determinant_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : RepresentedSurface g H)
    (ev : A →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : Continuous ev)
    (detOne : Set.range (fun a : H => (a.val : A)) = {a | (ev a).det = 1})
    (stable : ∀ a : A, (∀ j, a * ((x.val j).val : A) = ((x.val j).val : A) * a) → a ≠ 0 →
      (ev a).det ≠ 0)
    {W : Set H} (openW : IsOpen W) (stab : ∀ b : H, b • x = x → b ∈ W) :
    ∃ N : Set (RepresentedSurface g H), IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, ∀ z ∈ N, ∀ a : H, a • y = z → a ∈ W := by
  letI : FirstCountableTopology Aˣ := Units.isOpenEmbedding_val.isEmbedding.isInducing.firstCountableTopology
  letI : FirstCountableTopology H := Topology.IsInducing.subtypeVal.firstCountableTopology
  letI : FirstCountableTopology (RepresentedSurface g H) :=
    Topology.IsInducing.firstCountableTopology
      (show Topology.IsInducing (Subtype.val : RepresentedSurface g H → (Fin g × Bool → H)) from
        ⟨rfl⟩)
  exact HitchinSlice.exists_transporter_neighborhood_of_sequences (G := H) x
    (extractRepresentedTransporters x ev continuous_ev detOne stable) openW stab

/-- Irreducibility makes every nonzero matrix commuting with all the
generators invertible. This supplies the limiting intertwiner
condition in the matrix case. -/
theorem det_ne_zero_of_irreducible_commutant
    {ι J : Type*} [Fintype ι] [DecidableEq ι] (u : J → Matrix ι ι ℂ)
    (irreducible : ∀ V : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ V → (u j).mulVec v ∈ V) → V = ⊥ ∨ V = ⊤)
    (a : Matrix ι ι ℂ) (ha : ∀ j, a * u j = u j * a) (nonzero : a ≠ 0) :
    a.det ≠ 0 := by
  have invariant (j : J) (v : ι → ℂ) (hv : v ∈ LinearMap.ker a.mulVecLin) :
      (u j).mulVec v ∈ LinearMap.ker a.mulVecLin := by
    change a.mulVec ((u j).mulVec v) = 0
    have hv0 : a.mulVec v = 0 := hv
    rw [Matrix.mulVec_mulVec,ha j,← Matrix.mulVec_mulVec,hv0,Matrix.mulVec_zero]
  obtain bot | top := irreducible (LinearMap.ker a.mulVecLin) invariant
  · have injective : Function.Injective a.mulVecLin := LinearMap.ker_eq_bot.mp bot
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det a).mp
      (Matrix.mulVec_injective_iff_isUnit.mp injective))
  · have eq : a.mulVecLin = 0 := LinearMap.ker_eq_top.mp top
    apply False.elim
    apply nonzero
    ext i j
    have entry := congrFun (DFunLike.congr_fun eq (Pi.single j (1 : ℂ))) i
    simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,LinearMap.zero_apply,
      Pi.zero_apply,Matrix.zero_apply] using! entry

/-- An endomorphism commuting with an irreducible complex tuple is
scalar, by invariance of any of its eigenspaces. -/
theorem scalar_of_irreducible_commutant
    {ι J : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : J → Matrix ι ι ℂ)
    (irreducible : ∀ V : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ V → (u j).mulVec v ∈ V) → V = ⊥ ∨ V = ⊤)
    (a : Matrix ι ι ℂ) (commutes : ∀ j, a * u j = u j * a) :
    ∃ c : ℂ, a = c • (1 : Matrix ι ι ℂ) := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue a.mulVecLin
  let V := Module.End.eigenspace a.mulVecLin c
  have invariant (j : J) (v : ι → ℂ) (hv : v ∈ V) : (u j).mulVec v ∈ V := by
    have hv' : a.mulVec v = c • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    change a.mulVec ((u j).mulVec v) = c • (u j).mulVec v
    rw [Matrix.mulVec_mulVec,commutes j,← Matrix.mulVec_mulVec,hv']
    exact (u j).mulVecLin.map_smul c v
  obtain h | h := irreducible V invariant
  · exact (hc h).elim
  · refine ⟨c,Matrix.toLin'.injective ?_⟩
    rw [map_smul,Matrix.toLin'_one,Matrix.toLin'_apply']
    apply LinearMap.ext
    intro v
    exact Module.End.mem_eigenspace_iff.mp (show v ∈ V by rw [h]; exact Submodule.mem_top)

section MatrixRepresentations

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Units of the complex matrix algebra with determinant one. -/
def determinantOneMatrixUnits (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix ι ι ℂ)ˣ :=
  (Units.map Matrix.detMonoidHom).ker

/-- Irreducible determinant-one surface representations have local
transporter control up to their actual stabilizer. -/
theorem irreducibleDeterminantOne_exists_transporter_neighborhood
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : RepresentedSurface g (determinantOneMatrixUnits ι))
    (irreducible : ∀ V : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ V → ((x.val j).val : Matrix ι ι ℂ).mulVec v ∈ V) → V = ⊥ ∨ V = ⊤)
    {W : Set (determinantOneMatrixUnits ι)} (openW : IsOpen W)
    (stab : ∀ b : determinantOneMatrixUnits ι, b • x = x → b ∈ W) :
    ∃ N : Set (RepresentedSurface g (determinantOneMatrixUnits ι)), IsOpen N ∧ x ∈ N ∧
      ∀ y : RepresentedSurface g (determinantOneMatrixUnits ι), y ∈ N →
        ∀ z ∈ N, ∀ a : determinantOneMatrixUnits ι, a • y = z → a ∈ W := by
  apply representedSurface_exists_transporter_neighborhood_of_determinant_one x
    (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) continuous_id ?_ ?_ openW stab
  · ext a
    constructor
    · rintro ⟨u,rfl⟩
      exact congrArg Units.val u.property
    · intro ha
      change a.det = 1 at ha
      have unit : IsUnit a := (Matrix.isUnit_iff_isUnit_det a).mpr (ha.symm ▸ isUnit_one)
      refine ⟨⟨unit.unit, ?_⟩,unit.unit_spec⟩
      apply Units.ext
      change ((unit.unit : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ).det = 1
      rw [unit.unit_spec,ha]
  · exact det_ne_zero_of_irreducible_commutant (fun j => (x.val j).val.val) irreducible

/-- Over the irreducible determinant-one locus the stabilizer acts
trivially on the represented tuples. Hence equivalent tuples have
transporters arbitrarily close to the identity locally. -/
theorem irreducibleDeterminantOne_orbitTransportersNearIdentity
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : RepresentedSurface g (determinantOneMatrixUnits ι))
    (irreducible : ∀ V : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ V → ((x.val j).val : Matrix ι ι ℂ).mulVec v ∈ V) → V = ⊥ ∨ V = ⊤) :
    HitchinSlice.OrbitTransportersNearIdentity (G := determinantOneMatrixUnits ι) x := by
  apply HitchinSlice.orbitTransportersNearIdentity_of_trivial_stabilizer_action x
    (fun _ => irreducibleDeterminantOne_exists_transporter_neighborhood x irreducible)
  intro a ha y
  have commutes (j : Fin g × Bool) :
      (a.val : Matrix ι ι ℂ) * (x.val j).val.val = (x.val j).val.val * (a.val : Matrix ι ι ℂ) := by
    have eq := congrArg (fun z : RepresentedSurface g (determinantOneMatrixUnits ι) =>
      (z.val j).val) ha
    change a.val * (x.val j).val * a.val⁻¹ = (x.val j).val at eq
    have right := congrArg (fun b : (Matrix ι ι ℂ)ˣ => b * a.val) eq
    change (a.val * (x.val j).val * a.val⁻¹) * a.val = (x.val j).val * a.val at right
    rw [inv_mul_cancel_right] at right
    exact congrArg Units.val right
  obtain ⟨c,hc⟩ := scalar_of_irreducible_commutant
    (fun j => (x.val j).val.val) irreducible (a.val : Matrix ι ι ℂ) commutes
  apply Subtype.ext
  funext j
  apply Subtype.ext
  apply Units.ext
  change (a.val : Matrix ι ι ℂ) * (y.val j).val.val * (↑a.val⁻¹ : Matrix ι ι ℂ) =
    (y.val j).val.val
  have commuteY : (a.val : Matrix ι ι ℂ) * (y.val j).val.val =
      (y.val j).val.val * (a.val : Matrix ι ι ℂ) := by
    rw [hc,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [commuteY,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

/-- The centralizer of an irreducible determinant-one tuple is finite.
Its elements are scalar matrices whose scalar is an nth root of unity. -/
theorem irreducibleDeterminantOne_finite_centralizer
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : RepresentedSurface g (determinantOneMatrixUnits ι))
    (irreducible : ∀ V : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ V → ((x.val j).val : Matrix ι ι ℂ).mulVec v ∈ V) → V = ⊥ ∨ V = ⊤) :
    {a : determinantOneMatrixUnits ι | ∀ j, Commute a (x.val j)}.Finite := by
  let entry : determinantOneMatrixUnits ι → Matrix ι ι ℂ := fun a => a.val
  have injective : Function.Injective entry := fun _ _ h => Subtype.ext (Units.ext h)
  let poly := (Polynomial.X : Polynomial ℂ) ^ Fintype.card ι - Polynomial.C 1
  have polyNZ : poly ≠ 0 := Polynomial.X_pow_sub_C_ne_zero Fintype.card_pos 1
  have finiteRoots : {c | Polynomial.IsRoot poly c}.Finite := Polynomial.finite_setOf_isRoot polyNZ
  refine (Set.Finite.preimage injective.injOn
    (finiteRoots.image (fun c : ℂ => c • (1 : Matrix ι ι ℂ)))).subset ?_
  intro a ha
  have eq (j : Fin g × Bool) : entry a * (x.val j).val.val = (x.val j).val.val * entry a :=
    congrArg (fun b : determinantOneMatrixUnits ι => (b.val : Matrix ι ι ℂ)) (ha j).eq
  obtain ⟨c,hc⟩ := scalar_of_irreducible_commutant
    (fun j => (x.val j).val.val) irreducible (entry a) eq
  refine ⟨c,?_,hc.symm⟩
  have det : (entry a).det = 1 := congrArg Units.val a.property
  rw [hc,Matrix.det_smul,Matrix.det_one,mul_one] at det
  change Polynomial.IsRoot poly c
  simp [Polynomial.IsRoot,poly,det]

set_option maxHeartbeats 800000 in
/-- The orbit quotient of actual irreducible determinant-one surface
representations has a local chart from the exponential solution
product. The invariant form and Lie algebra exponential chart give
the smooth model upstairs. -/
theorem irreducibleDeterminantOne_exists_orbitChart
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {L : Submodule ℝ (Matrix ι ι ℂ)}
    (chart : MatrixGroupExponentialChart (determinantOneMatrixUnits ι) L)
    (ρ : Weil.SurfaceGroup g →* determinantOneMatrixUnits ι)
    (inv : ∀ a : determinantOneMatrixUnits ι, ∀ v : L, matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ determinantOneMatrixUnits ι)
    (pairing : L ≃ₗ[ℝ] Module.Dual ℝ L)
    (preserves : ∀ a x y, pairing (matrixAdjointOn (determinantOneMatrixUnits ι) L inv a x)
      (matrixAdjointOn (determinantOneMatrixUnits ι) L inv a y) = pairing x y)
    (irreducible : ∀ V : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ V → ((ρ (PresentedGroup.of j)).val : Matrix ι ι ℂ).mulVec v ∈ V) →
        V = ⊥ ∨ V = ⊤) :
    let G := determinantOneMatrixUnits ι
    let K := (surfaceRelationCLM G L inv ρ).ker
    let Q := MulAction.orbitRel.Quotient G (RepresentedSurface g G)
    ∃ S : Submodule ℝ K, ∃ U : Set S, ∃ V : Set Q,
      IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ HitchinSlice.orbitMk (representedSurfacePoint ρ) ∈ V ∧
      Nonempty (U ≃ₜ V) := by
  have finite := irreducibleDeterminantOne_finite_centralizer (representedSurfacePoint ρ) irreducible
  have centralizer := infinitesimalCentralizer_eq_zero_of_finite ρ inv expMem finite
  have near := irreducibleDeterminantOne_orbitTransportersNearIdentity (representedSurfacePoint ρ) irreducible
  obtain ⟨S,⟨P⟩⟩ := surfaceRepresentation_solutionProduct chart ρ inv expMem pairing preserves centralizer
  obtain ⟨U,V,hU,h0,hV,hx,e,_⟩ := representedSurface_orbitChart_of_product chart ρ inv expMem P near
  exact ⟨S,U,V,hU,h0,hV,hx,⟨e⟩⟩

end MatrixRepresentations

end NonlinearHodge.PaperGeometry.RelativeHolonomy
