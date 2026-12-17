import ComplexFiberBundle.Geometry.HodgeVariation.RawRelativeTensors
import ComplexFiberBundle.Geometry.HodgeVariation.RawPrincipalOrbit
import ComplexFiberBundle.Geometry.HodgeVariation.RawRightTranslation

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable {P S G ι : Type*} [TopologicalSpace P] [TopologicalSpace S]
    {A : Atlas P E S G ι} {U : Set B}


variable [Group G] [TopologicalSpace G] {η : Type*} {H : Charts G Z η} {e : η}

/-- Ordinary principal-bundle conditions on the holomorphic coordinate
system. The action is holomorphic jointly, the relative form is horizontal
and transforms by the inverse adjoint action. No real tensor occurs here. -/
structure PrincipalLaw (R : Coordinates A U F Z) (H : Charts G Z η) (e : η) : Prop where
  action : ∀ b ∈ U, ∀ i j k p g, p ∈ (A.c i).source → g ∈ (H.c k).source →
    A.R g p ∈ (A.c j).source → ∀ C ∈ R.charts i, ∀ D ∈ R.charts j,
    (b,A.c i p) ∈ C.c.source → (b,A.c j (A.R g p)) ∈ D.c.source →
    JointAction A H C D i j k (b,A.c i p) g
  annihilates : ∀ b ∈ U, ∀ i p, p ∈ (A.c i).source → ∀ C ∈ R.charts i,
    (b,A.c i p) ∈ C.c.source → ∀ w,
    C.a (C.c (b,A.c i p)) (fderiv ℝ (orbit A H e i C b p) (H.c e 1) w) = 0
  transforms : ∀ i g C D, C ∈ R.charts i → D ∈ R.charts (A.tr i g) →
    ∀ p ∈ C.c.source, p ∈ D.c.source → C.Preserves D id p (adjointAt H e g⁻¹)

namespace Coordinates

variable {R : Coordinates A U F Z}

theorem translation (hl : PrincipalLaw R H e) {i : ι} {g : G}
    {p : B × E} (hp : p ∈ U ×ˢ (A.c i).target) (w : B × E) :
    total R.K R.J (A.tr i g) p w = total R.K R.J i p w ∧
    ∀ v, R.Φ (A.tr i g) p v = adjointAt H e g⁻¹ (R.Φ i p v) := by
  have ht : p ∈ U ×ˢ (A.c (A.tr i g)).target := by rw [A.tr_target]; exact hp
  obtain ⟨C,hi,hc⟩ := R.cover i p hp
  obtain ⟨D,hj,hd⟩ := R.cover (A.tr i g) p ht
  obtain ⟨k,hg⟩ := H.cover g
  have a := (A.c i).map_target hp.2
  have b := (A.c (A.tr i g)).map_target ht.2
  have eq := A.tr_inv i g p.2 hp.2
  have ha := hl.action p.1 hp.1 i (A.tr i g) k ((A.c i).symm p.2) g a hg
    (eq ▸ b) C hi D hj
  rw [(A.c i).right_inv hp.2,← eq,(A.c (A.tr i g)).right_inv ht.2] at ha
  have hu : DifferentiableAt ℂ (C.transition D id) (C.c p) :=
    holomorphic_translate hp.2 hc hg (ha hc hd)
  constructor
  · rw [R.total_value hj hd,R.total_value hi hc]
    simpa only [fderiv_id,ContinuousLinearMap.id_apply,id_eq] using
      (Patch.tensor_natural hc hd (differentiableAt_id (𝕜 := ℝ) (x := p)) hu w).symm
  intro v
  rw [(R.values hj hd).2.2,(R.values hi hc).2.2]
  exact Patch.form_natural hc hd differentiableAt_id hu (hl.transforms i g C D hi hj p hc hd)
    v v (by simp)

variable {m : ℕ} {V : Set (Fin m → ℂ)} {S₀ : Coordinates A V F Z}

theorem action (hl : PrincipalLaw S₀ H e) :
    HolomorphicAction F A H V S₀.K S₀.J S₀.Φ := by
  intro b hb i j k p g hi hg hj
  obtain ⟨C,hi',hc⟩ := S₀.cover i (b,A.c i p) ⟨hb,(A.c i).map_source hi⟩
  obtain ⟨D,hj',hd⟩ := S₀.cover j (b,A.c j (A.R g p)) ⟨hb,(A.c j).map_source hj⟩
  exact ⟨S₀.adapted hi' hc,S₀.adapted hj' hd,S₀.inside _ _ hi',S₀.inside _ _ hj',
    hl.action b hb i j k p g hi hg hj C hi' D hj' hc hd⟩

theorem basic {κ : Type*} {D : Charts S (Fin 2 → ℝ) κ}
    (hg : ComplexSemisimple H e) (pr : Principal A D H)
    (hl : PrincipalLaw S₀ H e) :
    PrincipalHiggs A H e V S₀.Φ := by
  intro b hb i x hx
  constructor
  · intro w
    let p := (A.c i).symm x
    have hi : p ∈ (A.c i).source := (A.c i).map_target hx
    obtain ⟨C,hi',hc⟩ := S₀.cover i (b,A.c i p) ⟨hb,(A.c i).map_source hi⟩
    have h := horizontal hg pr C b p i hi hc (hl.annihilates b hb i p hi C hi' hc) w
    rw [← (S₀.values hi' hc).2.2,show A.c i p = x from (A.c i).right_inv hx] at h
    exact h
  exact fun g => (translation (i := i) (g := g) hl
    (p := (b,x)) ⟨hb,hx⟩ (0,0)).2

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ F] [FiniteDimensional ℂ Z]

theorem holomorphic (hl : PrincipalLaw R H e) :
    HolomorphicPair A F U R.K R.J R.Φ := by
  refine ⟨R.op,?_,?_,?_,?_,?_⟩
  · exact fun _ hb i _ hx => R.smooth (i := i) ⟨hb,hx⟩
  · intro b hb i j x hx hy w
    obtain ⟨C,hi,hc⟩ := R.cover i (b,x) ⟨hb,hx⟩
    obtain ⟨D,hj,hd⟩ := R.cover j (realChange A i j (b,x)) ⟨hb,(A.c j).map_source hy⟩
    rw [R.total_value hi hc]
    exact ((R.compatible hi hj hc hy hd).1 w).trans (R.total_value hj hd _).symm
  · intro b hb i j x hx hy v
    obtain ⟨C,hi,hc⟩ := R.cover i (b,x) ⟨hb,hx⟩
    obtain ⟨D,hj,hd⟩ := R.cover j (realChange A i j (b,x)) ⟨hb,(A.c j).map_source hy⟩
    rw [(R.values hi hc).2.2]
    exact ((R.compatible hi hj hc hy hd).2 v).trans
      (DFunLike.congr_fun (R.values hj hd).2.2 _).symm
  · exact fun b hb i g x hx w => (translation (i := i) (g := g) hl
      (p := (b,x)) ⟨hb,hx⟩ w).1
  · intro b hb i x hx
    obtain ⟨C,hi,hc⟩ := R.cover i (b,x) ⟨hb,hx⟩
    exact ⟨R.adapted hi hc,R.inside _ _ hi⟩

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
