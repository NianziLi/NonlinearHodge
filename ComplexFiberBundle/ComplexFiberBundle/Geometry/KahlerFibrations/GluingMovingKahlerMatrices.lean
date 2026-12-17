import ComplexFiberBundle.Geometry.KahlerFibrations.UnitaryRadialTransport
import ComplexFiberBundle.Geometry.DolbeaultOperators.SmoothGluingOfInducingLifts

/-! Li–Sheng, §4, Proposition 4.10. Glue patchwise associated
connections in the moving real frames of UnitaryRadialTransport.
The local matrices to be pasted will be constructed in the main theorem. -/

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.ComplexGeometry.AdaptedLifts (cut_sum support_inside finite_near smooth_weighted)
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u w
variable {ι : Type w} {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}

def applyReal (A : TotalModel n m → LiftMatrix n m) (u : Coord n)
    (z : TotalModel n m) : TotalModel n m := A z (u,star u)

/-- The equations of OneZeroConnection and AssociatedKahler, restricted
to an open subset of the base. Outside this subset matrices are arbitrary. -/
structure Patch (M : FiberMetric P) (d : DbarCoefficients n m S Y) (U : Set S) where
  coeff : S × Y → TotalModel n m → LiftMatrix n m
  smooth : ∀ i x, x ∈ (P.chart i).source → f x ∈ U →
    ContDiffAt ℝ ∞ (coeff i) (P.chart i x)
  projects : ∀ i x, x ∈ (P.chart i).source → f x ∈ U → ∀ b : Coord n,
    let w := doubledParts (positive (coeff i (P.chart i x)) b)
    (P.projectionD i x w.1, P.projectionD i x w.2) = (b, -(Complex.I • b))
  compatible : ∀ i j x, x ∈ (P.chart i).source → x ∈ (P.chart j).source →
    f x ∈ U → ∀ b : Coord n,
      let T := transitionD (P.chart i) (P.chart j) x
      let D := transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x)
      let w := doubledParts (positive (coeff i (P.chart i x)) b)
      doubledParts (positive (coeff j (P.chart j x)) (D b)) = (T w.1, T w.2)
  induces : ∀ i x, x ∈ (P.chart i).source → f x ∈ U → ∀ b : Coord n,
    let z := P.chart i x
    d i z b = (2 : ℝ)⁻¹ • ((applyReal (coeff i) b z).2 +
      P.J i z (applyReal (coeff i) (Complex.I • b) z).2)
  preserves : ∀ i x, x ∈ (P.chart i).source → f x ∈ U →
    ∀ u : Coord n, ∀ a b : Coord m,
      let z := P.chart i x
      let V := applyReal (coeff i) u
      fderiv ℝ (tensor M i) (z,(0,a),(0,b))
        (V z,fderiv ℝ V z (0,a),fderiv ℝ V z (0,b)) = 0

private lemma sumPair {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    (I : Finset ι) (a : ι → E) (b : ι → F) :
    (∑ i ∈ I, a i, ∑ i ∈ I, b i) = ∑ i ∈ I, (a i, b i) := by
  apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum]

private lemma sumParts (I : Finset ι) (r : ι → ℝ) (A : ι → LiftMatrix n m)
    (u : Coord n) :
    doubledParts (positive (∑ i ∈ I, r i • A i) u) =
      ∑ i ∈ I, r i • doubledParts (positive (A i) u) := by
  apply Prod.ext
  · simp only [doubledParts, positive, sum_apply,
      smul_apply, Prod.fst_sum, Prod.smul_mk, smul_add,
      Finset.sum_add_distrib]
  · simp only [doubledParts, positive, sum_apply,
      smul_apply, Prod.snd_sum, Prod.smul_mk, smul_sub,
      Finset.sum_sub_distrib, Finset.smul_sum]
    simp only [smul_comm Complex.I (_ : ℝ)]

private lemma sumDbar (I : Finset ι) (r : ι → ℝ) (A : ι → LiftMatrix n m)
    (u : Coord n) (J : Coord m →L[ℝ] Coord m) :
    let B := ∑ i ∈ I, r i • A i
    (2 : ℝ)⁻¹ • ((B (u,star u)).2 + J (B (Complex.I • u,star (Complex.I • u))).2) =
      ∑ i ∈ I, r i • ((2 : ℝ)⁻¹ •
        ((A i (u,star u)).2 + J (A i (Complex.I • u,star (Complex.I • u))).2)) := by
  simp only [sum_apply, smul_apply,
    Prod.snd_sum, Prod.smul_snd, map_sum, map_smul, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib]
  simp only [smul_comm ((2 : ℝ)⁻¹) (_ : ℝ)]

private lemma realDiff {A : TotalModel n m → LiftMatrix n m} {z : TotalModel n m}
    (h : ContDiffAt ℝ ∞ A z) (u : Coord n) :
    DifferentiableAt ℝ (applyReal A u) z := by
  let L : LiftMatrix n m →ₗ[ℝ] TotalModel n m :=
    { toFun := fun K => K (u,star u)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact L.toContinuousLinearMap.differentiableAt.comp z (h.differentiableAt (by simp))

/-- Differentiating a vertical slice avoids derivatives of the base weights. -/
private lemma verticalSum (I : Finset ι) (r : ι → ℝ)
    (V : TotalModel n m → TotalModel n m) (F : ι → TotalModel n m → TotalModel n m)
    (z : TotalModel n m) (hv : DifferentiableAt ℝ V z)
    (hf : ∀ i ∈ I, DifferentiableAt ℝ (F i) z)
    (he : ∀ y, V (z.1,y) = ∑ i ∈ I, r i • F i (z.1,y)) (w : Coord m) :
    fderiv ℝ V z (0,w) = ∑ i ∈ I, r i • fderiv ℝ (F i) z (0,w) := by
  let L := ContinuousLinearMap.inr ℝ (Coord n) (Coord m)
  have h := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
  have hV := hv.hasFDerivAt.comp z.2 h
  have hF : HasFDerivAt (fun y => ∑ i ∈ I, r i • F i (z.1,y))
      (∑ i ∈ I, r i • (fderiv ℝ (F i) z).comp L) z.2 := by
    apply HasFDerivAt.fun_sum (A := fun i y => r i • F i (z.1,y))
    intro i hi
    exact ((hf i hi).hasFDerivAt.comp z.2 h).const_smul (r i)
  rw [← funext he] at hF
  have hEq := congrArg (fun T : Coord m →L[ℝ] TotalModel n m => T w) (hV.unique hF)
  simp only [sum_apply, smul_apply] at hEq
  exact hEq

private lemma baseCoord (P : ComplexBundle n m Y f) (i : S × Y)
    (x : X) (hx : x ∈ (P.chart i).source) :
    (chartAt (Coord n) i.1).symm (P.chart i x).1 = f x := by
  rw [P.chart_eq i x hx]
  exact (chartAt (Coord n) i.1).left_inv (P.inBase i x hx)

variable {U : ι → Set S} (H : ∀ j, Patch M d (U j))
    (ρ : PartitionOfUnity ι S Set.univ)

def pasteMatrix (i : S × Y) (z : TotalModel n m) : LiftMatrix n m :=
  ∑ᶠ j, ρ j ((chartAt (Coord n) i.1).symm z.1) • (H j).coeff i z

private lemma pasteSlice (i : S × Y) (x : X) (hx : x ∈ (P.chart i).source)
    (y : Coord m) :
    pasteMatrix H ρ i ((P.chart i x).1,y) =
      ∑ j ∈ ρ.finsupport (f x), ρ j (f x) • (H j).coeff i ((P.chart i x).1,y) := by
  simp only [pasteMatrix, baseCoord P i x hx]
  refine cut_sum (fun j => ρ j (f x)) _ (fun j hj => (ρ.mem_finsupport _).mpr hj) _ ?_
  intro j hj
  rw [hj, zero_smul]

private lemma pasteAt (i : S × Y) (x : X) (hx : x ∈ (P.chart i).source) :
    pasteMatrix H ρ i (P.chart i x) =
      ∑ j ∈ ρ.finsupport (f x), ρ j (f x) • (H j).coeff i (P.chart i x) :=
  pasteSlice H ρ i x hx (P.chart i x).2

variable (hs : ρ.IsSubordinate U)
    (hρ : ∀ (j : ι) (s : S), ContDiffOn ℝ ∞
      (fun z => ρ j ((chartAt (Coord n) s).symm z)) (chartAt (Coord n) s).target)

omit [TopologicalSpace X] [T2Space X] [T2Space S] in
include hs in
private lemma insidePatch (x : X) (j : ι) (hj : j ∈ ρ.finsupport (f x)) :
    f x ∈ U j :=
  support_inside ρ hs j _ ((ρ.mem_finsupport _).mp hj)

include hs hρ in
private lemma pasteSmooth (i : S × Y) (x : X) (hx : x ∈ (P.chart i).source) :
    ContDiffAt ℝ ∞ (pasteMatrix H ρ i) (P.chart i x) := by
  let e := chartAt (Coord n) i.1
  have ht : (P.chart i x).1 ∈ e.target := by
    rw [P.chart_eq i x hx]
    exact e.map_source (P.inBase i x hx)
  let c : TotalModel n m → S := fun z => e.symm z.1
  have hc : ContinuousAt c (P.chart i x) :=
    (e.symm.continuousAt ht).comp continuous_fst.continuousAt
  refine smooth_weighted ρ hs c _ hc (fun j => (H j).coeff i) ?_ ?_
  · intro j
    exact ((hρ j i.1).contDiffAt (e.open_target.mem_nhds ht)).comp _
      contDiff_fst.contDiffAt
  · intro j hj
    have eq : c (P.chart i x) = f x := baseCoord P i x hx
    rw [eq] at hj
    exact (H j).smooth i x hx hj

/-- The locally finite weighted matrices define a global connection.
The partition is evaluated only in the base variable. -/
def pasted (hs : ρ.IsSubordinate U)
    (hρ : ∀ (j : ι) (s : S), ContDiffOn ℝ ∞
      (fun z => ρ j ((chartAt (Coord n) s).symm z)) (chartAt (Coord n) s).target) :
    OneZeroConnection P where
  coeff := pasteMatrix H ρ
  smooth := pasteSmooth H ρ hs hρ
  projects := by
    intro i x hx b
    dsimp only
    rw [pasteAt H ρ i x hx, sumParts]
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      map_sum, map_smul]
    rw [sumPair]
    have h1 := ρ.sum_finsupport (Set.mem_univ (f x))
    conv_rhs =>
      rw [← one_smul ℝ (b, -(Complex.I • b)), ← h1, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← (H j).projects i x hx (insidePatch ρ hs x j hj) b]
    rfl
  compatible := by
    intro i k x hi hk b
    dsimp only
    rw [pasteAt H ρ i x hi, pasteAt H ρ k x hk, sumParts, sumParts]
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      map_sum, map_smul]
    rw [sumPair]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(H j).compatible i k x hi hk (insidePatch ρ hs x j hj) b]
    rfl

include hs hρ in
theorem pastedAssociated : AssociatedKahler M d (pasted H ρ hs hρ) := by
  constructor
  · intro i z hz b
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ (P.chart i).source, P.chart i x = z :=
      ⟨_,(P.chart i).map_target hz,(P.chart i).right_inv hz⟩
    simp only [field, realCoefficient, pasted]
    rw [pasteAt H ρ i x hx]
    rw [sumDbar]
    have h1 := ρ.sum_finsupport (Set.mem_univ (f x))
    conv_lhs =>
      rw [← one_smul ℝ (d i (P.chart i x) b), ← h1, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(H j).induces i x hx (insidePatch ρ hs x j hj) b]
    rfl
  · intro i z hz u a b
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ (P.chart i).source, P.chart i x = z :=
      ⟨_,(P.chart i).map_target hz,(P.chart i).right_inv hz⟩
    let z := P.chart i x
    let V := field (pasted H ρ hs hρ) i u
    let F := fun j => applyReal ((H j).coeff i) u
    let I := ρ.finsupport (f x)
    let r := fun j => ρ j (f x)
    have hV : DifferentiableAt ℝ V z :=
      realDiff (pasteSmooth H ρ hs hρ i x hx) u
    have hF : ∀ j ∈ I, DifferentiableAt ℝ (F j) z := fun j hj =>
      realDiff ((H j).smooth i x hx (insidePatch ρ hs x j hj)) u
    have he : ∀ y, V (z.1,y) = ∑ j ∈ I, r j • F j (z.1,y) := by
      intro y
      change pasteMatrix H ρ i ((P.chart i x).1,y) (u,star u) = _
      rw [pasteSlice H ρ i x hx y]
      simp only [sum_apply, smul_apply]
      rfl
    have hv := verticalSum I r V F z hV hF he
    have h0 : V z = ∑ j ∈ I, r j • F j z := he z.2
    change fderiv ℝ (tensor M i) (z,(0,a),(0,b))
      (V z,fderiv ℝ V z (0,a),fderiv ℝ V z (0,b)) = 0
    rw [h0,hv a,hv b,sumPair I (fun j => r j • fderiv ℝ (F j) z (0,a)),
      sumPair,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    change fderiv ℝ (tensor M i) (z,(0,a),(0,b))
      (r j • (F j z,fderiv ℝ (F j) z (0,a),fderiv ℝ (F j) z (0,b))) = 0
    rw [map_smul]
    have hj0 : fderiv ℝ (tensor M i) (z,(0,a),(0,b))
        (F j z,fderiv ℝ (F j) z (0,a),fderiv ℝ (F j) z (0,b)) = 0 :=
      (H j).preserves i x hx (insidePatch ρ hs x j hj) u a b
    rw [hj0, smul_zero]

/-- No choice of partition is needed in the hypotheses of this local-to-global
principle for smooth Hausdorff σ-compact bases. -/
theorem associatedOfPatches [SigmaCompactSpace S] [IsManifold 𝓘(ℝ,Coord n) ∞ S]
    (U : ι → Set S) (hU : ∀ j, IsOpen (U j)) (cov : ∀ s, ∃ j, s ∈ U j)
    (H : ∀ j, Patch M d (U j)) :
    ∃ A : OneZeroConnection P, AssociatedKahler M d A := by
  have hcov : (Set.univ : Set S) ⊆ ⋃ j, U j := fun x _ => Set.mem_iUnion.mpr (cov x)
  obtain ⟨r,hr⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,Coord n) (isClosed_univ : IsClosed (Set.univ : Set S)) U hU hcov
  have hsm : ∀ j s, ContDiffOn ℝ ∞
      (fun z => r.toPartitionOfUnity j ((chartAt (Coord n) s).symm z))
        (chartAt (Coord n) s).target := by
    intro j s
    have h : ContMDiff 𝓘(ℝ,Coord n) 𝓘(ℝ) ∞ (r.toPartitionOfUnity j) :=
      (r j).contMDiff
    exact contMDiffOn_iff_contDiffOn.mp (h.comp_contMDiffOn contMDiffOn_chart_symm)
  exact ⟨_,pastedAssociated H r.toPartitionOfUnity hr hsm⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport

end
