import ComplexFiberBundle.Geometry.GaugeTheory.HitchinIdempotentDeformation

/-! # Normalizing a nearby matrix multiplication -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Mat" => Matrix ι ι ℂ
local notation "Vec" => (ι → ℂ)
local notation "Bilin" => Mat →L[ℂ] (Mat →L[ℂ] Mat)

private def columnFrame (p : ι) : Vec →L[ℂ] Mat :=
  (show Vec →ₗ[ℂ] Mat from
    { toFun := fun v => Matrix.of fun i j => if j = p then v i else 0
      map_add' := by intro v w; ext i j; by_cases h : j = p <;> simp [h]
      map_smul' := by intro c v; ext i j; by_cases h : j = p <;> simp [h] }).toContinuousLinearMap

private def columnRead (p : ι) : Mat →L[ℂ] Vec :=
  (show Mat →ₗ[ℂ] Vec from
    { toFun := fun a i => a i p
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }).toContinuousLinearMap

omit [Nonempty ι] in
private theorem columnRead_frame (p : ι) (v : Vec) : columnRead p (columnFrame p v) = v := by
  funext i
  change (if p = p then v i else 0) = v i
  simp

omit [Nonempty ι] in
private theorem mul_columnFrame (p : ι) (a : Mat) (v : Vec) :
    a * columnFrame p v = columnFrame p (a.mulVec v) := by
  ext i j
  by_cases hj : j = p <;> simp [columnFrame,hj,Matrix.mul_apply,Matrix.mulVec,dotProduct]

omit [Nonempty ι] in
private theorem mul_matrixUnit_column (p : ι) (a : Mat) :
    a * Matrix.single p p 1 = columnFrame p (columnRead p a) := by
  ext i j
  by_cases hj : j = p <;> simp [columnFrame,columnRead,hj,Ne.symm,Matrix.mul_apply,Matrix.single,ite_and]

private theorem contDiffAt_normalized_entry
    {P A V : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (m : P → A →L[ℂ] A →L[ℂ] A) (N : P → V →L[ℂ] A)
    (read : A →L[ℂ] ℂ) (v : V) (p : P) (a : A)
    (hm : ContDiffAt ℂ ω m p) (hn : ContDiffAt ℂ ω N p) :
    ContDiffAt ℂ ω (fun q : P × A => read (m q.1 q.2 (N q.1 v))) (p,a) := by
  have hm0 : ContDiffAt ℂ ω (fun q : P × A => m q.1) (p,a) := hm.comp _ contDiffAt_fst
  have hn0 : ContDiffAt ℂ ω (fun q : P × A => N q.1) (p,a) := hn.comp _ contDiffAt_fst
  exact read.contDiff.contDiffAt.comp _
    ((hm0.clm_apply contDiffAt_snd).clm_apply (hn0.clm_apply contDiffAt_const))

omit [Nonempty ι] in
set_option maxHeartbeats 2600000 in
/-- Every nearby associative multiplication is carried to ordinary
matrix multiplication by a linear equivalence depending
holomorphically on the multiplication. -/
theorem exists_analytic_matrix_normalization_of_associative (p : ι) :
    let base : Bilin := ContinuousLinearMap.mul ℂ Mat
    ∃ repr : Bilin → Mat → Mat,
      (∀ a, repr 0 a = a) ∧
      (∀ a, AnalyticAt ℂ (fun q : Bilin × Mat => repr q.1 q.2) (0,a)) ∧
      ∀ᶠ d in 𝓝 (0 : Bilin),
        (∀ a b c, (base+d) ((base+d) a b) c = (base+d) a ((base+d) b c)) →
        ∃ e : Mat ≃ₗ[ℂ] Mat, (∀ a, e a = repr d a) ∧
          ∀ a b, e ((base+d) a b) = e a * e b := by
  classical
  let base : Bilin := ContinuousLinearMap.mul ℂ Mat
  obtain ⟨e,e0,eSmooth,eSolved⟩ := exists_matrix_idempotent_deformation p
  let col := columnFrame p
  let read := columnRead p
  let R (d : Bilin) : Mat →L[ℂ] Mat := (base+d).flip (e d)
  let B (d : Bilin) : Vec →L[ℂ] Vec := read.comp ((R d).comp col)
  have R0 (a : Mat) : R 0 a = col (read a) := by
    change (base+0) a (e 0) = _
    rw [add_zero,e0]
    exact mul_matrixUnit_column p a
  have B0 : B 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change read (R 0 (col v)) = v
    rw [R0,columnRead_frame,columnRead_frame]
  let N (d : Bilin) : Vec →L[ℂ] Mat := (R d).comp (col.comp (Ring.inverse (B d)))
  have N0 : N 0 = col := by
    apply ContinuousLinearMap.ext
    intro v
    change R 0 (col ((Ring.inverse (B 0)) v)) = col v
    rw [B0,Ring.inverse_one]
    change R 0 (col v) = col v
    rw [R0,columnRead_frame]
  let repr (d : Bilin) (a : Mat) : Mat := Matrix.of fun i j =>
    read ((base+d) a (N d (Pi.single j (1 : ℂ)))) i
  have repr0 (a : Mat) : repr 0 a = a := by
    ext i j
    change read ((base+0) a (N 0 (Pi.single j 1))) i = a i j
    rw [add_zero,N0]
    change read (a * col (Pi.single j 1)) i = _
    rw [mul_columnFrame,columnRead_frame,Matrix.mulVec_single_one]
    rfl
  have addBase : ContDiffAt ℂ ω (fun d : Bilin => base+d) 0 := contDiffAt_const.add contDiffAt_id
  let flip : Bilin →L[ℂ] Bilin := matrixBilinearFlip
  have flipped : ContDiffAt ℂ ω (fun d : Bilin => flip (base + d)) 0 :=
    flip.contDiff.contDiffAt.comp 0 addBase
  have Rsmooth : ContDiffAt ℂ ω R 0 := flipped.clm_apply eSmooth
  let composeCol := (ContinuousLinearMap.compL ℂ Vec Mat Mat).flip col
  let composeRead := ContinuousLinearMap.compL ℂ Vec Mat Vec read
  have Bsmooth : ContDiffAt ℂ ω B 0 :=
    (composeRead.contDiff.comp composeCol.contDiff).contDiffAt.comp _ Rsmooth
  have invAt : AnalyticAt ℂ (Ring.inverse : (Vec →L[ℂ] Vec) → Vec →L[ℂ] Vec) (B 0) :=
    B0.symm ▸ analyticAt_inverse (1 : (Vec →L[ℂ] Vec)ˣ)
  have binv : ContDiffAt ℂ ω (fun d => Ring.inverse (B d)) 0 := invAt.contDiffAt.comp _ Bsmooth
  have nSmooth : ContDiffAt ℂ ω N 0 :=
    ((ContinuousLinearMap.compL ℂ Vec Mat Mat).contDiff.contDiffAt.comp _ Rsmooth).clm_apply
      ((ContinuousLinearMap.compL ℂ Vec Vec Mat col).contDiff.contDiffAt.comp _ binv)
  have reprAnalytic (a : Mat) : AnalyticAt ℂ (fun q : Bilin × Mat => repr q.1 q.2) (0,a) := by
    let entries (q : Bilin × Mat) : ι → ι → ℂ := fun i j =>
      read ((base+q.1) q.2 (N q.1 (Pi.single j 1))) i
    have hs : ContDiffAt ℂ ω entries (0,a) := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => by
      let readEntry := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).comp read
      exact contDiffAt_normalized_entry (fun d => base + d) N readEntry (Pi.single j 1) 0 a addBase nSmooth
    let ofEntries := (Matrix.ofLinearEquiv (R := ℂ) (m := ι) (n := ι) (α := ℂ)).toContinuousLinearEquiv
    exact (ofEntries.contDiff.contDiffAt.comp (0,a) hs).analyticAt
  have nearUnit : ∀ᶠ d in 𝓝 (0 : Bilin), IsUnit (B d) :=
    Bsmooth.continuousAt.eventually (Units.isOpen.eventually_mem (x := B 0) (by
      change IsUnit (B 0)
      rw [B0]
      exact isUnit_one))
  have nearR : ∀ᶠ d in 𝓝 (0 : Bilin), ‖R d - R 0‖ < 1 := by
    have h : ContinuousAt (fun d : Bilin => ‖R d - R 0‖) 0 := (Rsmooth.continuousAt.sub continuousAt_const).norm
    exact h.eventually (show Iio (1 : ℝ) ∈ 𝓝 ‖R 0 - R 0‖ by simp [Iio_mem_nhds])
  let reprLinear (d : Bilin) : Mat →ₗ[ℂ] Mat :=
    { toFun := repr d
      map_add' := by
        intro a b
        ext i j
        change read ((base+d) (a+b) (N d (Pi.single j 1))) i =
          read ((base+d) a (N d (Pi.single j 1))) i + read ((base+d) b (N d (Pi.single j 1))) i
        rw [map_add,ContinuousLinearMap.add_apply,map_add,Pi.add_apply]
      map_smul' := by
        intro c a
        ext i j
        change read ((base+d) (c • a) (N d (Pi.single j 1))) i =
          c * read ((base+d) a (N d (Pi.single j 1))) i
        rw [map_smul,ContinuousLinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul] }
  let b := Matrix.stdBasis ℂ ι ι
  let entries (d : Bilin) := LinearMap.toMatrix b b (reprLinear d)
  have entries0 : entries 0 = 1 := by
    have id : reprLinear 0 = LinearMap.id := LinearMap.ext repr0
    change LinearMap.toMatrix b b (reprLinear 0) = 1
    rw [id,LinearMap.toMatrix_id]
  have entriesCont : ContinuousAt entries 0 := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    simp only [entries,LinearMap.toMatrix_apply]
    change ContinuousAt (fun d : Bilin => b.coord i (repr d (b j))) 0
    let atBasis (d : Bilin) : Bilin × Mat := (d,b j)
    have h : ContinuousAt atBasis 0 := continuousAt_id.prodMk continuousAt_const
    have hj : ContinuousAt (fun d => repr d (b j)) 0 :=
      ContinuousAt.comp (f := atBasis) (g := fun q : Bilin × Mat => repr q.1 q.2)
        (reprAnalytic (b j)).continuousAt h
    exact (b.coord i).toContinuousLinearMap.continuous.continuousAt.comp hj
  have nonSingular : ∀ᶠ d in 𝓝 (0 : Bilin), IsUnit (entries d).det := by
    have h : ContinuousAt (fun d : Bilin => (entries d).det) 0 :=
      continuous_id.matrix_det.continuousAt.comp entriesCont
    have nv : (entries 0).det ≠ 0 := by simp [entries0]
    exact (h.eventually (isOpen_ne.mem_nhds nv)).mono (fun _ hd => isUnit_iff_ne_zero.mpr hd)
  refine ⟨repr,repr0,reprAnalytic,?_⟩
  filter_upwards [nearUnit,nearR,eSolved,nonSingular] with d hd small ht isUnitDet assoc
  let m := base+d
  have ee : m (e d) (e d) = e d := ht assoc
  have idemp (a : Mat) : R d (R d a) = R d a := by
    change m (m a (e d)) (e d) = m a (e d)
    rw [assoc,ee]
  have nc (v : Vec) : read (N d v) = v := by
    change (B d * Ring.inverse (B d)) v = v
    rw [Ring.mul_inverse_cancel _ hd]
    rfl
  have nFixed (v : Vec) : R d (N d v) = N d v := idemp _
  have injectColumn (a : Mat) (fixed : R d a = a) (zeroCol : read a = 0) : a = 0 := by
    have ro : R 0 a = 0 := by rw [R0,zeroCol,map_zero]
    have n := (R d - R 0).le_opNorm a
    change ‖R d a - R 0 a‖ ≤ _ at n
    rw [fixed,ro,sub_zero] at n
    by_cases ha : a = 0
    · exact ha
    have strict := mul_lt_mul_of_pos_right small (norm_pos_iff.mpr ha)
    rw [one_mul] at strict
    exact False.elim ((not_le_of_gt strict) n)
  have fromCol (a : Mat) (fixed : R d a = a) : N d (read a) = a := by
    have hFix : R d (N d (read a) - a) = N d (read a) - a := by
      rw [map_sub,nFixed,fixed]
    have hCol : read (N d (read a) - a) = 0 := by rw [map_sub,nc,sub_self]
    exact sub_eq_zero.mp (injectColumn _ hFix hCol)
  have mulVecRepr (a : Mat) (v : Vec) : (repr d a).mulVec v = read (m a (N d v)) := by
    let lin := read.comp ((m a).comp (N d))
    have eq : (repr d a).mulVecLin = lin.toLinearMap := by
      apply (Pi.basisFun ℂ ι).ext
      intro j
      rw [Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      rfl
    exact DFunLike.congr_fun eq v
  let E : Mat ≃ₗ[ℂ] Mat := LinearEquiv.ofIsUnitDet (v := b) (v' := b) isUnitDet
  have equiv_apply (a : Mat) : E a = repr d a :=
    DFunLike.congr_fun (LinearEquiv.coe_ofIsUnitDet isUnitDet) a
  refine ⟨E,equiv_apply,?_⟩
  intro a c
  simp only [equiv_apply]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_apply',Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,mulVecRepr]
  have fixed : R d (m c (N d v)) = m c (N d v) := by
    change m (m c (N d v)) (e d) = _
    rw [assoc]
    exact congrArg (m c) (nFixed v)
  rw [fromCol _ fixed,assoc]

omit [Nonempty ι] in
set_option maxHeartbeats 1500000 in
/-- A normalization of a nearby matrix multiplication agrees up to
conjugation with any linear equivalence respecting the product. -/
theorem exists_analytic_matrix_normalization (p : ι) :
    let base : Bilin := ContinuousLinearMap.mul ℂ Mat
    ∃ repr : Bilin → Mat → Mat,
      (∀ a, repr 0 a = a) ∧
      (∀ a, AnalyticAt ℂ (fun q : Bilin × Mat => repr q.1 q.2) (0,a)) ∧
      ∀ᶠ d in 𝓝 (0 : Bilin), ∀ ev : Mat ≃ₗ[ℂ] Mat,
        (∀ a b, ev ((base+d) a b) = ev a * ev b) →
        ∃ w : Matˣ, ∀ a, ev a = (w : Mat) * repr d a * (↑w⁻¹ : Mat) := by
  letI : Nonempty ι := ⟨p⟩
  obtain ⟨repr,h0,analytic,near⟩ := exists_analytic_matrix_normalization_of_associative p
  refine ⟨repr,h0,analytic,?_⟩
  filter_upwards [near] with d hd ev mult
  let m := ContinuousLinearMap.mul ℂ Mat + d
  have assoc (a b c : Mat) : m (m a b) c = m a (m b c) := by
    apply ev.injective
    rw [mult,mult,mult,mult,mul_assoc]
  obtain ⟨e,he,emul⟩ := hd assoc
  let lin := e.symm.trans ev
  have agrees (a b : Mat) : e.symm (a*b) = m (e.symm a) (e.symm b) := by
    apply e.injective
    rw [emul,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
  have mul (a b : Mat) : lin (a*b) = lin a * lin b := by
    change ev (e.symm (a*b)) = ev (e.symm a) * ev (e.symm b)
    rw [agrees,mult]
  have one : lin 1 = 1 := by
    obtain ⟨a,ha⟩ := lin.surjective 1
    simpa only [ha,one_mul,mul_one] using (mul 1 a).symm
  let f := AlgEquiv.ofLinearEquiv lin one mul
  obtain ⟨w,hw⟩ := matrixAlgEquiv_is_conjugation f
  refine ⟨w,fun a => ?_⟩
  have eq := hw (e a)
  change ev (e.symm (e a)) = (w : Mat) * e a * (↑w⁻¹ : Mat) at eq
  rw [LinearEquiv.symm_apply_apply,he] at eq
  exact eq

omit [Nonempty ι] in
/-- Continuous normalization of a matrix multiplication near the ordinary one. -/
theorem exists_continuous_matrix_normalization (p : ι) :
    let base : Bilin := ContinuousLinearMap.mul ℂ Mat
    ∃ repr : Bilin → Mat → Mat,
      (∀ a, repr 0 a = a) ∧
      (∀ a, ContinuousAt (fun q : Bilin × Mat => repr q.1 q.2) (0,a)) ∧
      ∀ᶠ d in 𝓝 (0 : Bilin), ∀ ev : Mat ≃ₗ[ℂ] Mat,
        (∀ a b, ev ((base+d) a b) = ev a * ev b) →
        ∃ w : Matˣ, ∀ a, ev a = (w : Mat) * repr d a * (↑w⁻¹ : Mat) := by
  obtain ⟨repr,atZero,analytic,near⟩ := exists_analytic_matrix_normalization p
  exact ⟨repr,atZero,fun a => (analytic a).continuousAt,near⟩

end NonlinearHodge.PaperGeometry.RelativeHolonomy
