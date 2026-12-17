import ComplexFiberBundle.Geometry.AssociatedBundles.RelativeBundleCharts

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff Classical
open NzLean.HolomorphicConnections.ReductionCharts
open NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Corollary236
universe u w
section Bundles
variable {S E V G X : Type u} {ι : Type w} [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [ChartedSpace E S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [TopologicalSpace X] {U : Domains S ι}
  (P : Principal U E V G X) (F Y : Type u)
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y]
variable {P F Y}
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [IsScalarTower ℝ ℂ F]

section Patching

variable [IsScalarTower ℝ ℂ E]

/-- Local representatives of an effective connection before imposing the
principal gauge law. -/
def liftedForms (B : Effective P F Y) : Forms U E V where
  coeff i s := (linearLift V G F Y).comp (B.coeff i s)
  off i s hs := by
    apply LinearMap.ext
    intro v
    change linearLift V G F Y (B.coeff i s v) = 0
    rw [B.off i s hs]
    simp
  smooth i b x hb hi v := B.smooth i b x hb hi v (linearLift V G F Y)

/-- A local principal form in frame j expressed in frame i by the full
affine gauge law. -/
def changed (P : Principal U E V G X) (a : Forms U E V)
    (j i : ι) (s : S) : E →ₗ[ℂ] V :=
  (P.turn j i s).toLinearMap.comp
    ((LinearMap.id : E →ₗ[ℂ] E).prod (a.coeff j s))

def patch (P : Principal U E V G X) (w : Weights U E) (a : Forms U E V)
    (i : ι) (s : S) : E →ₗ[ℂ] V :=
  if s ∈ U.dom i then ∑ᶠ j, w.val j s • changed P a j i s else 0

theorem patch_apply (P : Principal U E V G X) (w : Weights U E)
    (a : Forms U E V) (i : ι) (s : S) (hi : s ∈ U.dom i) (v : E)
    (t : Finset ι) (ht : ∀ j, w.val j s ≠ 0 → j ∈ t) :
    patch P w a i s v = ∑ j ∈ t, w.val j s • changed P a j i s v := by
  have he : (∑ᶠ j, w.val j s • changed P a j i s) =
      ∑ j ∈ t, w.val j s • changed P a j i s := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    apply ht j
    intro hz
    apply hj
    change w.val j s • changed P a j i s = 0
    rw [hz, zero_smul]
  rw [patch, if_pos hi, he, LinearMap.sum_apply] <;> rfl

/-- Affine averaging of local principal forms. The locally finite support
is used before differentiating the sum. -/
def patched (P : Principal U E V G X) (w : Weights U E)
    (a : Forms U E V) : Connection P where
  a :=
    { coeff := patch P w a
      off := by
        intro i s hs
        rw [patch, if_neg hs]
      smooth := by
        intro i b x hb hi v
        obtain ⟨t,ht⟩ := w.nearby (b x)
        have term : ∀ j, ContDiffAt ℝ ∞
            (fun z => w.val j (b z) • changed P a j i (b z) (velocity b z v)) x := by
          intro j
          by_cases hj : b x ∈ U.dom j
          · exact real_smul (w.smooth j b x hb)
              (P.turn_smooth j i hb hj hi v (a.smooth j b x hb hj v))
          · have hz : ContDiffAt ℝ ∞ (fun _ : E => (0 : V)) x := contDiffAt_const
            apply hz.congr_of_eventuallyEq
            filter_upwards [hb.realSmooth.continuousAt (w.outside j (b x) hj)] with z hz'
            rw [hz', zero_smul]
        have finite : ∀ l : Finset ι, ContDiffAt ℝ ∞
            (fun z => ∑ j ∈ l, w.val j (b z) • changed P a j i (b z) (velocity b z v)) x := by
          intro l
          induction l using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact contDiffAt_const
          | @insert j l hj ih =>
            simp only [Finset.sum_insert hj]
            exact (term j).add ih
        apply (finite t).congr_of_eventuallyEq
        filter_upwards [hb.realSmooth.continuousAt ht,
          hb.realSmooth.continuousAt ((U.opens i).mem_nhds hi)] with z hz hzi
        exact patch_apply P w a i (b z) hzi (velocity b z v) t hz }
  compatible i k s hi hk v := by
    obtain ⟨t,ht,hu,hw⟩ := w.active s
    have ep : (v,∑ j ∈ t, w.val j s • changed P a j i s v) =
        ∑ j ∈ t, w.val j s • (v,changed P a j i s v) := by
      apply Prod.ext
      · change v = (ContinuousLinearMap.fst ℂ E V)
          (∑ j ∈ t, w.val j s • (v,changed P a j i s v))
        rw [map_sum]
        simp only [map_smul]
        change v = ∑ j ∈ t, w.val j s • v
        rw [← Finset.sum_smul, hw, one_smul]
      · change (∑ j ∈ t, w.val j s • changed P a j i s v) =
          (ContinuousLinearMap.snd ℂ E V)
            (∑ j ∈ t, w.val j s • (v,changed P a j i s v))
        rw [map_sum]
        simp only [map_smul]
        rfl
    change patch P w a k s v = P.turn i k s (v,patch P w a i s v)
    rw [patch_apply P w a k s hk v t ht, patch_apply P w a i s hi v t ht, ep, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul]
    exact congrArg (fun q : V => w.val j s • q)
      (P.turn_comp j i k s (hu j hj) hi hk v (a.coeff j s v))

theorem descend_patched (h : ActionHol V G F Y) (w : Weights U E)
    (B : Effective P F Y) : descend h (patched P w (liftedForms B)) = B := by
  apply effective_ext
  intro i s hi v
  obtain ⟨t,ht,hu,hw⟩ := w.active s
  change projectLie V G F Y (patch P w (liftedForms B) i s v) = B.coeff i s v
  rw [patch_apply P w (liftedForms B) i s hi v t ht, map_sum]
  calc
    _ = ∑ j ∈ t, w.val j s • B.coeff i s v := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul]
      exact congrArg (fun a : EffLie V G F Y => w.val j s • a)
        (B.standard j i s (hu j hj) hi v (linearLift V G F Y (B.coeff j s v))
          (project_linearLift V G F Y _)).symm
    _ = B.coeff i s v := by rw [← Finset.sum_smul, hw, one_smul]

/-- Patching zero local forms gives a principal connection. Patching
representatives of prescribed effective forms proves surjectivity. -/
theorem descent_and_existence (h : ActionHol V G F Y) (w : Weights U E) :
    Nonempty (Connection P) ∧ Function.Surjective (descend (P := P) h) := by
  constructor
  · let a : Forms U E V :=
      { coeff := fun _ _ => 0
        off := by
          intro i s _
          rfl
        smooth := by
          intro i b x hb hi v
          change ContDiffAt ℝ ∞ (fun _ : E => (0 : V)) x
          exact contDiffAt_const }
    exact ⟨patched P w a⟩
  · intro B
    exact ⟨patched P w (liftedForms B),descend_patched h w B⟩

end Patching

section Recovery

variable [FiniteDimensional ℂ F]

/-- Inverting the infinitesimal action recovers local effective principal
forms. The evaluation argument proves their real smoothness. -/
theorem associate_onto (h : ActionHol V G F Y) (iso : Function.Bijective (tauHat h)) :
    Function.Surjective (associate (P := P) h) := by
  intro D
  let e := LinearEquiv.ofBijective (tauHat h) iso
  let c := fun i s => (D.coeff i s).codRestrict (holSections F Y) (D.hol i s)
  let a := fun i s => e.symm.toLinearMap.comp (-(c i s))
  have ha : ∀ i s v, includeLie V G F Y (a i s v) = -(D.coeff i s v) := by
    intro i s v
    exact congrArg (fun Z : holSections F Y => (Z : Y → F))
      (e.apply_symm_apply (-(c i s v)))
  let B : Effective P F Y :=
    { coeff := a
      off := by
        intro i s hs
        apply LinearMap.ext
        intro v
        apply includeLie_injective V G F Y
        change includeLie V G F Y (a i s v) = includeLie V G F Y 0
        simp only [ha, D.off i s hs, LinearMap.zero_apply, neg_zero, map_zero]
      smooth := by
        intro i b x hb hi v L
        refine detected_smooth (includeLie V G F Y) (includeLie_injective V G F Y)
          (fun z => a i (b z) (velocity b z v)) x ?_ L
        intro y
        simp only [ha, Pi.neg_apply]
        exact (D.evaluation i b x hb hi v y).neg
      gaugeLaw := by
        intro i j s hi hj k hk hn v z hz
        trans projectLie V G F Y (P.turn i j s (v,z))
        · apply includeLie_injective V G F Y
          rw [ha, includeLie_project]
          funext y
          have hact : rho V G F (gauge P.atlas i j s • y) z =
              -D.coeff i s v (gauge P.atlas i j s • y) := by
            have he := ha i s v
            rw [← hz, includeLie_project] at he
            exact congrFun he (gauge P.atlas i j s • y)
          change -(D.coeff j s v y) = rho V G F y (P.turn i j s (v,z))
          rw [D.compatible i j s hi hj, turn_action h (P := P) i j s hi hj,
            hact, map_neg]
          abel
        · exact quotient_jet h P.lie (P.hol i j s hi hj) hk hn v rfl }
  refine ⟨B,?_⟩
  apply relative_ext
  intro i s v
  change -(includeLie V G F Y (a i s v)) = D.coeff i s v
  rw [ha, neg_neg]

end Recovery

section Affinity

theorem principal_lines : HasLines (fun A : Connection P => A.a.coeff) := by
  intro A B t
  let c : Forms U E V :=
    { coeff := A.a.coeff + t • (B.a.coeff - A.a.coeff)
      off := by
        intro i s hs
        change A.a.coeff i s + t • (B.a.coeff i s - A.a.coeff i s) = 0
        rw [A.a.off i s hs, B.a.off i s hs, sub_self, smul_zero, add_zero]
      smooth := by
        intro i b x hb hi v
        exact (A.a.smooth i b x hb hi v).add
          (real_smul (f := fun _ : E => t) contDiffAt_const
            ((B.a.smooth i b x hb hi v).sub (A.a.smooth i b x hb hi v))) }
  have hc : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ v,
      c.coeff j s v = P.turn i j s (v,c.coeff i s v) := by
    intro i j s hi hj v
    have ep : (v,A.a.coeff i s v + t • (B.a.coeff i s v - A.a.coeff i s v)) =
        (v,A.a.coeff i s v) + t • ((v,B.a.coeff i s v) - (v,A.a.coeff i s v)) := by
      apply Prod.ext
      · change v = v + t • (v - v)
        rw [sub_self, smul_zero, add_zero]
      · rfl
    change A.a.coeff j s v + t • (B.a.coeff j s v - A.a.coeff j s v) =
      P.turn i j s (v,A.a.coeff i s v + t • (B.a.coeff i s v - A.a.coeff i s v))
    rw [ep, map_add, map_smul, map_sub, A.compatible i j s hi hj,
      B.compatible i j s hi hj]
  exact ⟨⟨c,hc⟩,rfl⟩

theorem relative_lines : HasLines (fun D : Relative P F Y => D.coeff) := by
  intro A B t
  have lin : ∀ (a b : Y → F) (p : Y) (z : F),
      fieldIn F p (a + t • (b - a)) z =
        fieldIn F p a z + t • (fieldIn F p b z - fieldIn F p a z) := by
    intro a b p z
    simp only [fieldIn, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      map_add, map_smul, map_sub]
  let C : Relative P F Y :=
    { coeff := A.coeff + t • (B.coeff - A.coeff)
      off := by
        intro i s hs
        change A.coeff i s + t • (B.coeff i s - A.coeff i s) = 0
        rw [A.off i s hs, B.off i s hs, sub_self, smul_zero, add_zero]
      smooth := by
        intro i b x hb hi v y
        change ContDiffAt ℝ ∞ (fun z : E × F => fieldIn F y
          (A.coeff i (b z.1) (velocity b z.1 v) + t •
            (B.coeff i (b z.1) (velocity b z.1 v) -
              A.coeff i (b z.1) (velocity b z.1 v))) z.2) (x,chartAt F y y)
        simp only [lin]
        exact (A.smooth i b x hb hi v y).add
          (real_smul (f := fun _ : E × F => t) contDiffAt_const
            ((B.smooth i b x hb hi v y).sub (A.smooth i b x hb hi v y)))
      hol := by
        intro i s v
        exact (holSections F Y).add_mem (A.hol i s v)
          ((holSections F Y).smul_mem t
            ((holSections F Y).sub_mem (B.hol i s v) (A.hol i s v)))
      compatible := by
        intro i j s hi hj v y
        change A.coeff j s v y + t • (B.coeff j s v y - A.coeff j s v y) =
          back F (gauge P.atlas i j s) y
            (A.coeff i s v (gauge P.atlas i j s • y) + t •
              (B.coeff i s v (gauge P.atlas i j s • y) -
                A.coeff i s v (gauge P.atlas i j s • y))) -
          motion F (frameGerm P i j s) (chartAt E s s) y v
        have hc : ∀ a b q : F, (b - q) - (a - q) = b - a := by
          intro a b q
          abel
        rw [A.compatible i j s hi hj, B.compatible i j s hi hj,
          map_add, map_smul, map_sub, hc]
        abel }
  exact ⟨C,rfl⟩

theorem descend_affine (h : ActionHol V G F Y) :
    ChartAffine (descend (P := P) h) (fun A => A.a.coeff) Effective.coeff := by
  intro A B C t he
  funext i s
  apply LinearMap.ext
  intro v
  have hv : C.a.coeff i s v = A.a.coeff i s v + t • (B.a.coeff i s v - A.a.coeff i s v) :=
    congrArg (fun q : ι → S → E →ₗ[ℂ] V => q i s v) he
  change projectLie V G F Y (C.a.coeff i s v) =
    projectLie V G F Y (A.a.coeff i s v) + t •
      (projectLie V G F Y (B.a.coeff i s v) - projectLie V G F Y (A.a.coeff i s v))
  rw [hv, map_add, map_smul, map_sub]

/-- The affine equality is also reflected by the effective action. -/
theorem associate_line_iff (h : ActionHol V G F Y) (A B C : Effective P F Y) (t : ℂ) :
    (associate h C).coeff = (associate h A).coeff +
      t • ((associate h B).coeff - (associate h A).coeff) ↔
    C.coeff = A.coeff + t • (B.coeff - A.coeff) := by
  constructor
  · intro he
    funext i s
    apply LinearMap.ext
    intro v
    apply negativeAction_injective V G F Y
    change negativeAction V G F Y (C.coeff i s v) =
      negativeAction V G F Y (A.coeff i s v + t • (B.coeff i s v - A.coeff i s v))
    rw [map_add, map_smul, map_sub]
    exact congrArg (fun q : ι → S → E →ₗ[ℂ] (Y → F) => q i s v) he
  · intro he
    funext i s
    apply LinearMap.ext
    intro v
    have hv : C.coeff i s v = A.coeff i s v + t • (B.coeff i s v - A.coeff i s v) :=
      congrArg (fun q : ι → S → E →ₗ[ℂ] EffLie V G F Y => q i s v) he
    change negativeAction V G F Y (C.coeff i s v) =
      negativeAction V G F Y (A.coeff i s v) + t •
        (negativeAction V G F Y (B.coeff i s v) - negativeAction V G F Y (A.coeff i s v))
    rw [hv, map_add, map_smul, map_sub]

end Affinity

variable [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) 1 S] [T2Space S] [SigmaCompactSpace S]
  [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) 1 Y]

/-- Corollary 2.36. The three spaces are given in holomorphic product
frames, using the underlying real smooth structure for their coefficients.
The quotient equivalence sends the class of A to its effective connection.
The fiber equality identifies this equivalence relation with translation
by precisely A^(1,0)(S,n_P). The last implication gives an inverse affine
map on the entire space of relatively holomorphic pure connections. -/
theorem associatedConnections (P : Principal U E V G X) (h : ActionHol V G F Y)
    (cover : ∀ s : S, ∃ i, s ∈ U.dom i) :
    (Nonempty (Connection P) ∧ Nonempty (Effective P F Y) ∧
      Nonempty (Relative P F Y)) ∧
    (HasLines (fun A : Connection P => A.a.coeff) ∧
      HasLines (fun B : Effective P F Y => B.coeff) ∧
      HasLines (fun D : Relative P F Y => D.coeff)) ∧
    ChartAffine (induced (P := P) h) (fun A => A.a.coeff) Relative.coeff ∧
    (∀ (A : Connection P) (i : ι) (s : S), s ∈ U.dom i → ∀ (v : E) (y : Y),
      (v,(induced h A).coeff i s v y) = (v,-rho V G F y (A.a.coeff i s v)) ∧
      (v,(induced h A).coeff i s v y) =
        fderiv ℂ (fun z : E × V => (z.1,orbitIn V G F y y z.2))
          (chartAt E s s,chartAt V (1 : G) 1) (v,-A.a.coeff i s v)) ∧
    ChartAffine (descend (P := P) h) (fun A => A.a.coeff) Effective.coeff ∧
    Function.Surjective (descend (P := P) h) ∧
    (∀ (A : Connection P) (ν : KernelForms P F Y),
      descend h (translate A ν) = descend h A) ∧
    (∀ A B : Connection P, descend h A = descend h B ↔
      ∃! ν : KernelForms P F Y, B = translate A ν) ∧
    (∃ e : Quotient (Setoid.ker (descend (P := P) h)) ≃ Effective P F Y,
      ∀ A : Connection P, e (Quotient.mk _ A) = descend h A ∧
        induced h A = associate h (e (Quotient.mk _ A))) ∧
    ChartAffine (associate (P := P) h) Effective.coeff Relative.coeff ∧
    Function.Injective (associate (P := P) h) ∧
    (Function.Bijective (tauHat h) →
      Function.Bijective (associate (P := P) h) ∧
      ∃ e : Effective P F Y ≃ Relative P F Y,
        (∀ B, e B = associate h B) ∧
        ChartAffine e.symm Relative.coeff Effective.coeff) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : IsManifold 𝓘(ℝ,E) ∞ S :=
    NonlinearHodge.PaperGeometry.Submersion.underlyingRealManifold
  obtain ⟨w⟩ := weights_exist (E := E) cover
  obtain ⟨⟨A₀⟩,hs⟩ := descent_and_existence (P := P) h w
  have hd := descend_affine (P := P) h
  have hi := associate_injective (P := P) h
  have hp := principal_lines (P := P)
  have he : HasLines (fun B : Effective P F Y => B.coeff) := by
    intro A B t
    obtain ⟨a,rfl⟩ := hs A
    obtain ⟨b,rfl⟩ := hs B
    obtain ⟨c,hc⟩ := hp a b t
    exact ⟨descend h c,hd a b c t hc⟩
  have hf : ChartAffine (associate (P := P) h) Effective.coeff Relative.coeff := by
    intro A B C t hc
    exact (associate_line_iff h A B C t).mpr hc
  obtain ⟨q,hq⟩ := quotient_equivalence (descend (P := P) h) hs
  refine ⟨⟨⟨A₀⟩,⟨descend h A₀⟩,⟨induced h A₀⟩⟩,
    ⟨hp,he,relative_lines (P := P) (F := F) (Y := Y)⟩, ?_, ?_,
    hd,hs,descend_translate h,descent_fiber h,?_,hf,hi,?_⟩
  · intro A B C t hc
    exact hf (descend h A) (descend h B) (descend h C) t (hd A B C t hc)
  · intro A i s _ v y
    exact induced_graph h A i s v y
  · refine ⟨q,?_⟩
    intro A
    exact ⟨hq A, congrArg (associate h) (hq A).symm⟩
  · intro iso
    have bij : Function.Bijective (associate (P := P) h) :=
      ⟨hi,associate_onto (P := P) h iso⟩
    let e : Effective P F Y ≃ Relative P F Y := Equiv.ofBijective _ bij
    refine ⟨bij,e,fun _ => rfl,?_⟩
    intro A B C t hc
    apply (associate_line_iff h (e.symm A) (e.symm B) (e.symm C) t).mp
    change (e (e.symm C)).coeff = (e (e.symm A)).coeff +
      t • ((e (e.symm B)).coeff - (e (e.symm A)).coeff)
    simpa only [e.apply_symm_apply] using hc

end Bundles

end NzLean.ComplexGeometry.Corollary236

end
