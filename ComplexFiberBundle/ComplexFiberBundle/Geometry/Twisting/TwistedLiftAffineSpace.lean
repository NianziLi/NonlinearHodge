import ComplexFiberBundle.Geometry.Twisting.VerticalBracketTests
import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerDolbeaultTorsor

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts

noncomputable section

open scoped Manifold ContDiff
open TopologicalSpace
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §6.1, Lemma 6.8
(lem:twisted_affine_space, line 2330). The proof follows the affine
argument of Lemma 4.9 with a common arbitrary smooth twist.

The bundle is ComplexFiberBundleOver of Definition 2.1. The lifting
conditions in the statement use the actual vertical (0,1) eigenspaces.
The imported chart calculations prove that the projected brackets in
the relative Koszul formula have the ordinary Lie bracket as their
underlying tangent vector. Every vertical tangent vector extends to
a smooth test germ by vertical_extension. The metric is presented by
its real symmetric form with fiberwise closed fundamental form.

Existence is the separate assertion of Proposition 6.9. The parent
Theorem 1.16 (= 6.32) still requires the moduli spaces for arbitrary
curve families and the nonabelian Hodge comparison. -/

universe u v w z

variable {B F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × F) X] [IsManifold 𝓘(ℝ, B × F) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver B F X S Y) (H : Dolbeault P) (g : VerticalMetric P)

/-- The complex vector space A^{1,0}(S, a_{X/S}). Smoothness is on
the total space and parallelism is imposed in every fiber direction. -/
def parallelForms (hbar : DolbeaultCondition P H) (G : Kahler P H g) :
    Submodule ℂ (Forms P) where
  carrier := {d | FamilySmooth P.f (displacement P d) ∧ Parallel P H g d}
  zero_mem' := by
    have hb := (barLifts_iff P H).mpr hbar
    have hz : FamilySmooth P.f (displacement P (0 : Forms P)) := by
      rw [map_zero]
      intro a b
      exact regular_zero (B := B) (F := F) a
    refine ⟨hz, (parallel_iff P H g hb G 0 hz).mpr ?_⟩
    rw [map_zero]
    constructor
    · intro a b U W _ _
      change lieOmega P H g a (0 : X → B × F) U W = 0
      have h := lieOmega_add P H g a (0 : X → B × F) 0 U W
        (regular_zero a) (regular_zero a)
      rw [zero_add] at h
      linarith only [h]
    · intro a b U W _ _
      change mixed P H g a (0 : X → B × F) 0 U W = 0
      have h := mixed_add P H g a (0 : X → B × F) 0 0 0 U W
        (regular_zero a) (regular_zero a) (regular_zero a) (regular_zero a)
      simp only [zero_add] at h
      linarith only [h]
  add_mem' := by
    intro d e hd he
    have hb := (barLifts_iff P H).mpr hbar
    change FamilySmooth P.f (displacement P d) ∧ Parallel P H g d at hd
    change FamilySmooth P.f (displacement P e) ∧ Parallel P H g e at he
    have pd := (parallel_iff P H g hb G d hd.1).mp hd.2
    have pe := (parallel_iff P H g hb G e he.1).mp he.2
    have hde : FamilySmooth P.f (displacement P (d + e)) := by
      rw [map_add]
      exact family_add hd.1 he.1
    refine ⟨hde, (parallel_iff P H g hb G (d + e) hde).mpr ?_⟩
    rw [map_add]
    exact ⟨(preserves_add_iff P H g hd.1 he.1 pd.1).mpr pe.1,
      (lifts_add_iff P H g hd.1 he.1 pd.2).mpr pe.2⟩
  smul_mem' := by
    intro c d hd
    change FamilySmooth P.f (displacement P d) ∧ Parallel P H g d at hd
    change FamilySmooth P.f (displacement P (c • d)) ∧ Parallel P H g (c • d)
    constructor
    · intro a b
      rw [sample_displacement, column_smul, ← sample_displacement]
      exact hd.1 a (c • b)
    · intro a b U W hu hw
      rw [column_smul]
      exact hd.2 a (c • b) U W hu hw

/-- Real splittings with prescribed Dolbeault component. Preservation
of ω is imposed on the original splitting. After translation by θ̃ the
complex lifting bracket must lie in P.T01. By lift10_translate this
translation adds exactly θ̃ to the complex (1,0) lift. -/
def solutions (theta : Forms P) : Set (X → B →ₗ[ℝ] (B × F)) :=
  {L | FixedBar P H L ∧ FamilySmooth P.f L ∧
    (∀ x b, baseDifferential P x (L x b) = b) ∧
    PreservesOmega P H g L ∧ LiftCondition P (L + displacement P theta)}

/-- The geometric lifting condition can be read in the paired equations
for every smooth splitting in the prescribed Dolbeault class. -/
private theorem mem_solutions_iff (G : Kahler P H g)
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (L : X → B →ₗ[ℝ] (B × F)) :
    L ∈ solutions P H g theta ↔ FixedBar P H L ∧ FamilySmooth P.f L ∧
      (∀ x b, baseDifferential P x (L x b) = b) ∧
      PreservesOmega P H g L ∧ Lifts P H g (L + displacement P theta) := by
  have step (hf : FixedBar P H L) (hs : FamilySmooth P.f L) :
      Lifts P H g (L + displacement P theta) ↔ LiftCondition P (L + displacement P theta) := by
    have hfix : FixedBar P H (L + displacement P theta) :=
      (fixedBar_iff P H L hf (L + displacement P theta)).mpr ⟨theta, rfl⟩
    exact lifts_iff_geometric P H g G _ (family_add hs htheta)
      (fixedBar_right P H _ hfix)
  constructor
  · rintro ⟨hf, hs, hr, hp, ht⟩
    exact ⟨hf, hs, hr, hp, (step hf hs).mpr ht⟩
  · rintro ⟨hf, hs, hr, hp, ht⟩
    exact ⟨hf, hs, hr, hp, (step hf hs).mp ht⟩

/-- The common twist cancels in the difference of the two mixed
brackets. No holomorphicity or parallelism of the twist is assumed. -/
theorem translate_iff (hbar : DolbeaultCondition P H) (G : Kahler P H g)
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (L : X → B →ₗ[ℝ] (B × F)) (hL : L ∈ solutions P H g theta) (d : Forms P) :
    L + displacement P d ∈ solutions P H g theta ↔ d ∈ parallelForms P H g hbar G := by
  have hbar' := (barLifts_iff P H).mpr hbar
  rw [mem_solutions_iff P H g G theta htheta L] at hL
  rw [mem_solutions_iff P H g G theta htheta (L + displacement P d)]
  rcases hL with ⟨hfix, sl, _, hl, ht⟩
  have st := family_add sl htheta
  have step (sd : FamilySmooth P.f (displacement P d)) :
      (PreservesOmega P H g (L + displacement P d) ∧
        Lifts P H g ((L + displacement P d) + displacement P theta)) ↔
          Parallel P H g d := by
    rw [show (L + displacement P d) + displacement P theta =
        (L + displacement P theta) + displacement P d by abel,
      preserves_add_iff P H g sl sd hl, lifts_add_iff P H g st sd ht,
      parallel_iff P H g hbar' G d sd]
  constructor
  · rintro ⟨_, sadd, _, hm, hk⟩
    have sd := family_sub sadd sl
    rw [show L + displacement P d - L = displacement P d by abel] at sd
    exact ⟨sd, (step sd).mp ⟨hm, hk⟩⟩
  · intro hd
    change FamilySmooth P.f (displacement P d) ∧ Parallel P H g d at hd
    have hb : FixedBar P H (L + displacement P d) :=
      (fixedBar_iff P H L hfix (L + displacement P d)).mpr ⟨d, rfl⟩
    exact ⟨hb, family_add sl hd.1, fixedBar_right P H _ hb, (step hd.1).mpr hd.2⟩

/-- Lemma 6.8. Whenever the solution space is nonempty, it is an
additive torsor over the complex vector space of parallel-field-valued
(1,0)-forms. The second conclusion identifies its geometric translations
and gives their uniqueness in both directions. -/
theorem twistedSymplecticLifts_affine
    (hbar : DolbeaultCondition P H) (G : Kahler P H g)
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (hne : (solutions P H g theta).Nonempty) :
    Nonempty (AddTorsor ↥(parallelForms P H g hbar G) ↥(solutions P H g theta)) ∧
    ∀ L ∈ solutions P H g theta, ∀ K : X → B →ₗ[ℝ] (B × F),
      K ∈ solutions P H g theta ↔
        ∃! d : ↥(parallelForms P H g hbar G), K = L + displacement P d.val := by
  let A := solutions P H g theta
  let M := parallelForms P H g hbar G
  have closed (L : X → B →ₗ[ℝ] (B × F)) (hL : L ∈ A) (d : ↥M) :
      L + displacement P d.val ∈ A :=
    (translate_iff P H g hbar G theta htheta L hL d.val).mpr d.property
  have coset (L : X → B →ₗ[ℝ] (B × F)) (hL : L ∈ A)
      (K : X → B →ₗ[ℝ] (B × F)) :
      K ∈ A ↔ ∃! d : ↥M, K = L + displacement P d.val := by
    constructor
    · intro hK
      have hbl : FixedBar P H L := by
        rcases hL with ⟨h, _⟩
        exact h
      have hbk : FixedBar P H K := by
        rcases hK with ⟨h, _⟩
        exact h
      obtain ⟨d, hd⟩ := (fixedBar_iff P H L hbl K).mp hbk
      have hm : d ∈ M := by
        apply (translate_iff P H g hbar G theta htheta L hL d).mp
        rw [← hd]
        exact hK
      refine ⟨⟨d, hm⟩, hd, ?_⟩
      intro e he
      apply Subtype.ext
      apply displacement_injective P
      exact add_left_cancel (he.symm.trans hd)
    · rintro ⟨d, hd, _⟩
      rw [hd]
      exact closed L hL d
  have uniqueChange (p q : ↥A) : ∃! d : ↥M, p.val = q.val + displacement P d.val :=
    (coset q.val q.property p.val).mp p.property
  let act (d : ↥M) (p : ↥A) : ↥A :=
    ⟨p.val + displacement P d.val, closed p.val p.property d⟩
  let difference (p q : ↥A) : ↥M := Classical.choose (uniqueChange p q).exists
  have spec (p q : ↥A) : p.val = q.val + displacement P (difference p q).val :=
    Classical.choose_spec (uniqueChange p q).exists
  have zeroAct (p : ↥A) : act 0 p = p := by
    apply Subtype.ext
    change p.val + displacement P (0 : Forms P) = p.val
    rw [map_zero, add_zero]
  have addAct (d e : ↥M) (p : ↥A) : act (d + e) p = act d (act e p) := by
    apply Subtype.ext
    change p.val + displacement P (d.val + e.val) =
      (p.val + displacement P e.val) + displacement P d.val
    rw [map_add]
    abel
  have diffAct (p q : ↥A) : act (difference p q) q = p := by
    apply Subtype.ext
    exact (spec p q).symm
  have actDiff (d : ↥M) (p : ↥A) : difference (act d p) p = d := by
    apply (uniqueChange (act d p) p).unique
    · exact spec (act d p) p
    · rfl
  have hp : Nonempty ↥A := by
    obtain ⟨p, h⟩ := hne
    exact ⟨⟨p, h⟩⟩
  let T : AddTorsor ↥M ↥A :=
    { vadd := act
      zero_vadd := zeroAct
      add_vadd := addAct
      vsub := difference
      nonempty := hp
      vsub_vadd' := diffAct
      vadd_vsub' := actDiff }
  exact ⟨⟨T⟩, coset⟩

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts