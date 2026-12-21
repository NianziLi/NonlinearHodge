import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesOnCosets

/-! Existence of maximal compact overgroups on the semisimple factor.

Choose a compact overgroup minimizing the dimension of the space of
invariant forms on the adjoint representation. A conjugate of the
compact real form supplies a positive invariant form. Its stabilizer is
compact, and every compact enlargement must still fix this same form. -/

noncomputable section
open Filter Topology Set
open scoped Manifold ContDiff
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

section Invariants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsTopologicalGroup G]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [SMulCommClass ℂ ℝ E]
    [SMulCommClass ℝ ℂ E] [FiniteDimensional ℝ (Op E)]
    {B : E →L[ℂ] Op E} {U : Submodule ℝ E}

/-- Invariant sesquilinear forms, using H to represent forms by operators. -/
def fixedForms (H : Herm E) (F : G →* Op E) (A : Subgroup G) : Submodule ℂ (Op E) where
  carrier := {p | ∀ x ∈ A, H.dag (F x) * p * F x = p}
  zero_mem' := fun _ _ => by rw [mul_zero,zero_mul]
  add_mem' := by
    intro p q hp hq x hx
    rw [mul_add,add_mul,hp x hx,hq x hx]
  smul_mem' := by
    intro z p hp x hx
    rw [mul_smul_comm,smul_mul_assoc,hp x hx]

private theorem conjugateForm (H : Herm E) {a b : Op E} (hab : a*b = 1) (hba : b*a = 1)
    (x : Op E) : H.gram (b*x*a) = 1 ↔ H.dag x * H.gram b * x = H.gram b := by
  have eq (p q : Op E) : H.gram (p*q) = H.dag q * H.gram p * q := by
    unfold Herm.gram
    rw [H.dag_mul]
    simp only [mul_assoc]
  constructor
  · intro h
    have t := eq (b*x*a) b
    rw [mul_assoc (b*x),hab,mul_one,h,mul_one,eq b x] at t
    exact t
  · intro h
    rw [eq,eq b x,h,← eq b a,hba]
    unfold Herm.gram
    rw [H.dag_one,mul_one]

private theorem invariantCompact (u : RealForm B U) (F : G →* Op E)
    (im : Set.range F = identityAut B) (sheets : CoveringSheets F (identityAut B))
    (ker : IsCompact {g : G | F g = 1}) (A : Subgroup G) (hA : IsCompact (A : Set G)) :
    ∃ p ∈ fixedForms u.metric F A, ∃ D : Subgroup G, IsCompact (D : Set G) ∧
      ∀ x : G, x ∈ D ↔ u.metric.dag (F x) * p * F x = p := by
  let K := F '' (A : Set G)
  have hk : IsCompact K := hA.image sheets.1
  have one : (1 : Op E) ∈ K := ⟨1,A.one_mem,map_one F⟩
  have km : ∀ k ∈ K, ∀ l ∈ K, k*l ∈ K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,A.mul_mem hx hy,map_mul F x y⟩
  have ka : K ⊆ identityAut B := im ▸ Set.image_subset_range _ _
  obtain ⟨a,ha,b,hab,hba,hk'⟩ := compactConjugation u K hk one km ka
  obtain ⟨g,hg⟩ : a ∈ Set.range F := im.symm ▸ ha
  have hi : F g⁻¹ = b := by
    calc
      F g⁻¹ = F g⁻¹ * (a*b) := by rw [hab,mul_one]
      _ = b := by rw [← mul_assoc,← hg,← map_mul,inv_mul_cancel,map_one,one_mul]
  let P := unitaryPreimage u.metric F
  have hc : IsCompact (P : Set G) := by
    have e : (P : Set G) = F ⁻¹' unitaryPart B u.metric := by
      ext x
      exact ⟨fun hx => ⟨im ▸ Set.mem_range_self x,hx⟩,fun hx => hx.2⟩
    rw [e]
    exact compactPreimage F im sheets ker (compactUnitary u) fun x hx => hx.1
  let D := P.map (MulAut.conj g).toMonoidHom
  refine ⟨u.metric.gram b,?_,D,?_,?_⟩
  · exact fun x hx => (conjugateForm u.metric hab hba _).mp (hk' _ ⟨x,hx,rfl⟩)
  · exact hc.image (show Continuous (fun x : G => g*x*g⁻¹) by fun_prop)
  · intro x
    have d : D = P.comap (MulAut.conj g).symm.toMonoidHom :=
      Subgroup.map_equiv_eq_comap_symm (MulAut.conj g) P
    rw [d,← conjugateForm u.metric hab hba]
    change u.metric.gram (F (g⁻¹*x*g)) = 1 ↔ _
    rw [map_mul,map_mul,hi,hg]

theorem compactMaximalOfCovering (u : RealForm B U) (F : G →* Op E)
    (im : Set.range F = identityAut B) (sheets : CoveringSheets F (identityAut B))
    (ker : IsCompact {g : G | F g = 1}) (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ∃ L : Subgroup G, K ≤ L ∧ IsMaximalCompact L := by
  classical
  let W := fixedForms u.metric F
  let T := fun n : ℕ => ∃ A : Subgroup G, K ≤ A ∧ IsCompact (A : Set G) ∧
    Module.finrank ℂ (W A) = n
  have ne : ∃ n, T n := ⟨_,K,le_rfl,hK,rfl⟩
  obtain ⟨A,hKA,hA,hmin⟩ := Nat.find_spec ne
  obtain ⟨p,hp,D,hD,hd⟩ := invariantCompact u F im sheets ker A hA
  have hAD : A ≤ D := fun x hx => (hd x).mpr (hp _ hx)
  refine ⟨D,hKA.trans hAD,hD,?_⟩
  intro M hM hDM
  have hAM := hAD.trans hDM
  have sub : W M ≤ W A := fun _ h x hx => h x (hAM hx)
  have low : Nat.find ne ≤ Module.finrank ℂ (W M) :=
    Nat.find_min' ne ⟨M,hKA.trans hAM,hM,rfl⟩
  have eq : W M = W A := Submodule.eq_of_le_of_finrank_eq sub
    (le_antisymm (Submodule.finrank_mono sub) (hmin.symm ▸ low))
  have hp' : p ∈ W M := by rw [eq]; exact hp
  exact fun x hx => (hd x).mpr (hp' _ hx)

end Invariants

theorem maximalCompactSemisimple (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (ss : SemisimpleAtIdentity G) (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier)) :
    ∃ L : Subgroup G.carrier, K ≤ L ∧ IsMaximalCompact L := by
  let _ : IsTopologicalGroup G.carrier := {
    continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous
    continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous }
  let _ : LieGroup 𝓘(ℂ,G.model) ∞ G.carrier := inferInstance
  let _ : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
  let _ : NormedSpace ℝ G.model := NormedSpace.restrictScalars ℝ ℂ G.model
  let _ : IsScalarTower ℝ ℂ G.model := ⟨fun r z x => by
    rw [Complex.real_smul]
    exact mul_smul (r : ℂ) z x⟩
  let _ : SMulCommClass ℝ ℂ G.model := ⟨fun r z x => smul_comm (r : ℂ) z x⟩
  let _ : SMulCommClass ℂ ℝ G.model := ⟨fun z r x => smul_comm z (r : ℂ) x⟩
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let _ : FiniteDimensional ℝ (Op G.model) := FiniteDimensional.trans ℝ ℂ (Op G.model)
  obtain ⟨F,B,hF,hB,hf,hd,hr,_,hs,hcenter,_,_,_,hcomm⟩ := adjointCovering G ss
  obtain ⟨B',hB',hex,_⟩ := CompactIntegration.compactFormProductRetraction G ss
  have beq : B' = B := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact (hB' x y).trans (hB x y).symm
  subst B'
  obtain ⟨U,P,u,real⟩ := hex
  have hc : IsCompact (P : Set G.carrier) := isCompact_iff_compactSpace.mpr real.1
  have hk : IsCompact {g : G.carrier | F g = 1} :=
    hc.of_isClosed_subset (isClosed_eq hs.1 continuous_const)
      (fun x hx => real.2.2.2.1 ((hcenter x).mp hx))
  exact compactMaximalOfCovering u F hr hs hk K hK

theorem maximalCompactSmall (n : ℕ) (S : Type) [Group S] [TopologicalSpace S]
    [ChartedSpace (Vec n) S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ,Vec n) ∞ S] (hm : HolMul (Vec n) S)
    (hi : MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) (fun s : S => s⁻¹))
    (hss : Semisimple (Vec n) S) (K : Subgroup S) (hK : IsCompact (K : Set S)) :
    ∃ L : Subgroup S, K ≤ L ∧ IsMaximalCompact L := by
  obtain ⟨ha,hg⟩ := analyticModel n S hm hi
  let G : ComplexManifold.{0} := .mk S (Vec n)
  let : Group G.carrier := inferInstanceAs (Group S)
  let : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier := hg
  let : ConnectedSpace G.carrier := inferInstanceAs (ConnectedSpace S)
  exact maximalCompactSemisimple G (semisimpleIdentity G hss) K hK

end ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
end
