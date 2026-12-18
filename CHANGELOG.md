# Changelog

All notable changes to this project will be documented in this file.

## 0.8.0 - 2026-12-18

### <!-- 0 -->Features

- `AddAssign` and `SubAssign` for `Lit` ([db5331f](db5331f4e33e9b3ee154827d1e94e99987bc3ac4))
- Bit operations on `Lit` and `Var` ([0a46d84](0a46d8409d83404e2a1284829e609de06d20a6e9))
- Introduce space in MCNF after `o` ([84b6a68](84b6a685ed636d0eb7eb10d8622deced65dfefe5))
- Support `max:` objectives ([#609](https://github.com/chrjabs/rustsat/pull/609)) ([58a2a1d](58a2a1d4dcb0b25611fe535a1729630a770ce7b6))
- [**breaking**] `Lit::lidx32` and `Lit::from_lidx` instead of bitwise operations ([28a31dc](28a31dc651826ccacf01237fa7dd3fbd86b208a5))
- Operators for generating formulas ([310029b](310029bde60abb5b7beb12a44aff32380cea42b2))
- Evaluate objectives when enumerating ([#630](https://github.com/chrjabs/rustsat/pull/630)) ([4fab2a7](4fab2a772f055e37b0cab727d47bc684e6f44940))
- Impl traits for `std::borrow::Cow<'_, Clause>` ([#694](https://github.com/chrjabs/rustsat/pull/694)) ([f30198f](f30198f0d150670e09a097f36c9484394e6665af))
- Improve objective normalization ([156533b](156533b67f8481bf3055fb8977c8a34d3d465e13))
- Add ability to get output literals ([998d0ed](998d0edd2cc8129404a7e8bd48019d55048c7fd5))
- `build_structure` method to ensure all inputs are included ([5f0bf4c](5f0bf4c272f460a18c7853ae00ae8b1f5f1d3dd1))
- Permutation and constraints output types ([49653f7](49653f75a4283fc16890708bbf1178e6e04343e5))
- Proof-logging for the pairwise AM1 encoding ([#763](https://github.com/chrjabs/rustsat/pull/763)) ([380209f](380209f5ab46b0ea3d98664a139ed908f4520466))
- Constructors for constraint sub-types ([3046cf5](3046cf5e1c381e741343758c51383c31a3de560f))
- Add `weight_sum` method to constraint sub-types ([965c6a7](965c6a7555757fc193156fd87884dd5eee12bf33))
- Expose `decompose_ref` methods for constraint sub-types ([19ee1d1](19ee1d199435c883083195e85e6f16513fc23096))
- `From` implementations for PB constraint sub-types from cards ([6eb1e85](6eb1e85641d142831cb7bbb200b97a020aa2e3bd))
- Implement `pigeons::ConstraintLike` for constraint sub-types ([9981dee](9981dee77e0d82b0b56fb504fb0256196fc045ea))
- Add atomic reification encodings for constraint sub-types ([2a254ea](2a254eaccc4451e812ed42412996d746c4421a4c))
- `evaluate` methods for constraint sub-types ([95473ee](95473eeccbfba545f30559962f5e847db66b4728))

### <!-- 1 -->Bug Fixes

- Update patch updates ([#585](https://github.com/chrjabs/rustsat/pull/585)) ([fb0f508](fb0f508528e71b9dbdd34498006be86bc6c70af2)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update patch updates to 0.28.1 ([#601](https://github.com/chrjabs/rustsat/pull/601)) ([ea369d0](ea369d084d576b0de0bc0ef3664fbcbf0ffb9dfb)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update patch updates ([#606](https://github.com/chrjabs/rustsat/pull/606)) ([140802d](140802d5f982460a381b09acff12d9f83f3dab9f)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate minijinja to 2.16.0 ([#607](https://github.com/chrjabs/rustsat/pull/607)) ([9556c7b](9556c7b7886d74c79598f1cf562da9321abffb9e)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate minijinja to 2.17.1 ([#617](https://github.com/chrjabs/rustsat/pull/617)) ([9e730e3](9e730e3b70591871556d8e8001a13b338f2d09c8)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate minijinja to 2.18.0 ([#626](https://github.com/chrjabs/rustsat/pull/626)) ([1aa3a0f](1aa3a0f7192f17481ed5c07facec329bd8c64bca)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Derive serde traits for tests ([d82a574](d82a574ee0e0bf817a104a2ee1d63ef1f65ab7a8))
- Update patch updates ([#641](https://github.com/chrjabs/rustsat/pull/641)) ([437b854](437b854498f872dc2fad43940c34e3381c8e24d0)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate minijinja to 2.19.0 ([#642](https://github.com/chrjabs/rustsat/pull/642)) ([6772663](6772663ced5e08e6820115efba78788dc7ed2656)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate similar to v3 ([#643](https://github.com/chrjabs/rustsat/pull/643)) ([10b479c](10b479ccd11754297a284be039257f8fd38b5b3f)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate similar to 3.1.0 ([#658](https://github.com/chrjabs/rustsat/pull/658)) ([3f2e69d](3f2e69d901e264281564373cd887c4a54a13fca1)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate minijinja to 2.20.0 ([#687](https://github.com/chrjabs/rustsat/pull/687)) ([1dc43a5](1dc43a59994b4e692a3b33dc8abf8f9852588657)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- `Objective::unweighted_2_weighted` was dropping duplicate softs ([9b83752](9b837526527b956cae0dfac6857307bdfb0fdf9e))
- Update patch updates ([#700](https://github.com/chrjabs/rustsat/pull/700)) ([1fc634f](1fc634ff824d7ed2839857329719a7c67b601e5e)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update pyo3 to fix security advisory ([9706648](9706648217f4c6a5bb34e47510b1fe8ed561ecc2)), https://github.com/advisories/GHSA-36hh-v3qg-5jq4
- Update rust crate minijinja to 2.21.0 ([#706](https://github.com/chrjabs/rustsat/pull/706)) ([d8e6443](d8e6443eed1d3af72080ca2eee0a30e80a0e199a)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Add `https` feature to `git2` ([#714](https://github.com/chrjabs/rustsat/pull/714)) ([d2c728e](d2c728e75f61470240f731c293700db81c6583ea))
- Update patch updates ([#734](https://github.com/chrjabs/rustsat/pull/734)) ([a74ae24](a74ae24794d884824b43ef630322b33cffa84bcf)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate minijinja to 2.23.0 ([#735](https://github.com/chrjabs/rustsat/pull/735)) ([925c20a](925c20a70d8c5dc5b3b1e7e192da8c9c04e3fe81)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate minijinja to 2.24.0 ([#740](https://github.com/chrjabs/rustsat/pull/740)) ([acb079e](acb079e4df3e6c19d47e2ba7a3cefaa3c65987fb)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate similar to 3.2.0 ([#742](https://github.com/chrjabs/rustsat/pull/742)) ([12df94d](12df94ddc5681d53e20dcf76ab52b35c1bb8c0d8)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- [**breaking**] Remove `pigeons::ConstraintLike` for equality constraints ([88571e4](88571e44ddb6e3cfbd695a1616cf3fb082b96646))
- Switch from chrono to time ([41f032c](41f032c27d7c8b7233847110fd5dad3d5975b34a))

### <!-- 2 -->Performance

- [**breaking**] Improve speed of collecting objectives ([c5473fd](c5473fd695e29b19a28e308ed247af1521603478)), fixes #697

### <!-- 3 -->Documentation

- Notable traits on docs.rs and webpage ([7f9a306](7f9a306ab40ef528f3c38a2f638642cea3e86256))

### <!-- 4 -->Testing

- Benches for parsers ([f5eb751](f5eb7514b9cf9d578aead921d0e04c368a6d97b3))
- Atomic constraint reification encodings ([86e990e](86e990e4c64a5a28320648f7250d76c52f05f6a0))

### <!-- 5 -->Refactor

- [**breaking**] Rewrite OPB parsers in `winnow` as iterators ([fa0cf65](fa0cf65148e082d7f001b67f75bbd552ea9e3483)), closes #562
- [**breaking**] Rewrite DIMACS parsers in `winnow` as iterators ([6b7a110](6b7a1102fa5c5c10f77c295c1c68732a803ce9e2)), closes #563
- [**breaking**] Custom error types instead of `anyhow` ([e5511a0](e5511a009bf2ac15c9d060ce7f3984e7faf6189f))
- [**breaking**] Parsers and writers take by value ([9b1fac1](9b1fac1e1e30f972c14137b8a9d8d33e8c3d91b7))
- Migrate `rustsat-tools` parsers to `winnow` ([9cd381b](9cd381b5b2feaac9b2f9f7fbdaaf8422468f72e5)), closes #564
- Switch to `mod.rs` for root modules ([257bfb6](257bfb6c2490c1f1347e6cb2521bcca3376f41b4))
- Define conditionally pub modules via macro ([e42a755](e42a7554a850ffc26814b1ff87a3e91d50980bf5))
- Use macro by example in solvertests ([d1994a1](d1994a18a30a836a30406f230d7f3313e98d33c3))
- Clean up unnecessary nesting of code ([75c8da5](75c8da577b6c21646667fb09f3fe7c8ff392e217))
- [**breaking**] Migrate all crates to rust edition 2024 ([#747](https://github.com/chrjabs/rustsat/pull/747)) ([9bf5e42](9bf5e42a3651314e103f5535e37c2b95985833da))
- Change traits to have associated types ([ba32c0b](ba32c0ba159bb2b927b7be64a39ea69d2f39a37a))
- Guard-based API for subproofs ([e93ffc1](e93ffc1e31f59c541e96cdb129cf4b410b595571))
- Use veripb reification notation ([c7167f0](c7167f0b2c22032464c830fb669791c9e13f2417))
- Use pigeons derivation macro ([4bd48d7](4bd48d78e7c34c94513b20614f86bc692c813105))

### <!-- 8 -->Miscellaneous Tasks

- Update msrv to 1.87.0 ([c998ffb](c998ffb955dec9b76530b0bb9cc6717b7654fda1))
- Update `pyo3` to 0.28.0 ([27a7d93](27a7d93aaefc3e7b649c772244c95ab209d859da)), closes #591, closes #593
- Update `rand` to 0.10.0 ([c077f00](c077f004ccbb1e6dc6429e75e31b21e4ae94dd94)), closes #592, closes #594
- Convert `allow` to `expect` for lints ([#596](https://github.com/chrjabs/rustsat/pull/596)) ([69b046d](69b046d090c4c51407278848a9f3de2926c6ed3c))
- Update and cleanup dependencies ([#619](https://github.com/chrjabs/rustsat/pull/619)) ([f7798bd](f7798bde002633cece47a50f3fb450b5adaa365d))
- Clippy fixes ([deed323](deed32353a9e2f85ddc4eae05fa786c13aff2928))
- Setup pre-push hooks ([021df8e](021df8e13253671991ca30db2dee9a1444721692))
- Rename directories containing vendored code ([dce5d83](dce5d831d2826724d6f2d1659097f86728f433ea))
- Update dev env and dev rust version ([#713](https://github.com/chrjabs/rustsat/pull/713)) ([1fb7fbe](1fb7fbebfc81927d9b46bcd3dc6002051bbff916))
- Some cleanup ([#722](https://github.com/chrjabs/rustsat/pull/722)) ([e921a10](e921a103da88da5726b5fc2e92bb1297b774c201))
- Use fewer and individual `use` statements ([4b63725](4b637252834f3beb1f9b761d7b2806cf7e801864))
- Remove some inline modules ([949fe3b](949fe3bc1eb3f440dcee5f6b024c7045ce733809))
- Loosen dependency strictness ([55dbd3e](55dbd3e9e93a6d5fc3c1f2afdb41dc2255db3330))
- Update lockfile ([dcb61bc](dcb61bc83b5faedae489d3d4254a1da72d2aff1d))
- Update dev environment ([#754](https://github.com/chrjabs/rustsat/pull/754)) ([f67ee81](f67ee81acbcaac764c84e114e02d6868a9705d20))
- Clippy lints ([fbada43](fbada4336d0a4ac41d023ed86f41fd2447da8d52))

<!-- generated by git-cliff -->

## rustsat-v0.7.5 - 2026-01-30

[1188126](1188126e06716b082859aa169d5e985cc75b37a6)...[603d72a](603d72ae169bebcb24901307600b93cb06174b84)

**NOTE**: this will be the last release before some major API changes that will arrive in v0.8.0.
Progress on the work related to the API changes is tracked [here](https://github.com/chrjabs/rustsat/milestone/5).

### <!-- 0 -->Features

- Compute value to totdb node ([c6d5be0](c6d5be0ca6bab1fb4e7d0151d820d8c2027e43c2))
- Allow accessing node database ([d88fd01](d88fd01d1ec345db5de02879d81674d0b857679b))
- 2-product am1 encoding (#539) ([ed5ac2c](ed5ac2cbb3025965681f336f0b36c1df4c7d282e))

### <!-- 1 -->Bug Fixes

- Properly handle offsets in totdb ([bc281b8](bc281b8efb096621a4cd51390aa919ca8966de76))
- Merging two unweighted trees with same unit weight ([e932e98](e932e987a1d2b912683a6667bc1698c6dc543b7e))
- Proper state handling ([10188ed](10188edfc85f3681f1caf4d8fad371c388b35e52))
- Typos ([422db78](422db78de54f661645ad73fb59d39ffc5b4c323a))
- Don't assert but return `None` (#548) ([27f9eea](27f9eea9d3e942b000c4a1a1ae46a8219f97e002))

### <!-- 5 -->Refactor

- Iterate over nodes in `leaf_iter` for `NodeDb` ([7753acd](7753acd28d3ab3a4ca4ba21a31834306fb5fddda))
- Remove recursion in building totalizer trees (#540) ([7be4b8b](7be4b8b939241a262ac36fee22e9eb83c80f738d))

<!-- generated by git-cliff -->

## 0.7.4 - 2025-10-18

**NOTE**: the feature `all` has been renamed to `_test` and `internals` to `_internals`.
This is _not_ treated as a breaking change, because both features were always intended as an internal features.
The leading underscore now properly marks the features as internal.

### Features

- `AsRef<Cl>` for `[Lit; N]`, `Vec`, and `Cl` ([#499](https://github.com/chrjabs/rustsat/pull/499)) ([6a4fe5b](6a4fe5ba9d2d3357d32d5e0224d0ca3f62f412f1))

### Bug Fixes

- Deadlock in external solver ([6b2f0bf](6b2f0bf1a6c8ceb1bcd3dd579f3744947560c9d2))
- Abstract timer and use `std::time::Instant` in `wasm` ([aadef69](aadef69472923d57e99a541c64376dbccaf3a855)), fixes #455
- Change timers from process time to thread time ([57261f5](57261f5c4993ad3bb1e38986ca9c238ed7a328d0))
- Use `web-time` for timing measurement on `wasm` (#467) ([50d67f2](50d67f2d3c93bd3ee906104b5f0eb353fb0b4665))
- Various dependency updates
- Changelogs for C and Python API ([8b66ace](8b66ace4d9aee334c5561f36b666e0a01201d9f0))
- Auto cfg in documentation (#497) ([c6623bf](c6623bf230c4e21218dd374ada9d8dada45cf0e2))

### Documentation

- Add note to make external solver non-verbose ([cb088b0](cb088b092ee66f6086175c0e3f1cfd01679f5851))

### Miscellaneous Tasks

- Fix labeler permissions ([25fc271](25fc271dcc0caa70d8cbabb44891e453bf0d148d))
- Make paths relative to cargo manifest ([87d6f2e](87d6f2e80ee6c757f57a31864f7e9aa1a325c2ab))
- Add newlines at end of templates ([1f931e6](1f931e61c21abd7f979c84b19df4feba71dc11d1))
- Add --check option ([f67835e](f67835ea3dc6ee6468c92e9b090a09d020732926))
- Switch CI to nix ([7c73dcf](7c73dcfdb7358ed64a1b70442daeb92a6fa39621))
- Skip mosts checks on draft PRs (#454) ([323116d](323116deedb6a30e93a6abae62687362540bfd45))
- Check wasm compatibility ([27f1000](27f10001b4f54e27a66382adfde21be5a17b7d2c))
- Update to pyo3 0.26.0 ([3167083](3167083835cd27593339989345429876146c9231))
- Update dev env and `release-plz` trusted publishing (#479) ([88ac9af](88ac9af539460231238c903dc7b7cfe1285c5048))
- Update dev env and dev rust version ([fb2070d](fb2070dc089876986ac11bd2791881527673fa86))
- Clippy ([844a209](844a2097c9eea05375d32f0c178f83cf3ac8d633))
- Include keep-sorted formatter ([46e505c](46e505cca3e50b7743c47288b2fb2610da3f1952))
- Add cargo-deny ([80ac88b](80ac88b7f9b3306c5b80218d1799319dc03c6117))
- Use new veripb ([006ddde](006ddde3d8bdb73ba5df79a4435607ee9a666a5a))
- Generate changelogs for C and Python API (#490) ([88aa787](88aa7878c95e82c0bc117491449b5a9ba620622b))
- Ignore commit hash links in typo checking (#493) ([04cf19b](04cf19bae3bdfdedecfa86798c746b4567dc6c51))

<!-- generated by git-cliff -->

## 0.7.3 - 2025-08-07

### Bug Fixes

- Incorrect parsing of DIMACS WCNF files with duplicate soft clauses ([#409](https://github.com/chrjabs/rustsat/pull/409)) ([34c73df](34c73df8fc960cd809d597a3c74cc064c4ea7331))
- Handle null pointers in empty ranges from solvers ([#418](https://github.com/chrjabs/rustsat/pull/418)) ([1a3f8f4](1a3f8f4ba8b2ae125b018a051906b018ab370697))
- `Totdb` only reserve variables the connection needs ([#435](https://github.com/chrjabs/rustsat/pull/435)) ([8f0f2f3](8f0f2f3d156d45456ef5a443e136224f24211485)), fixes #165

### Documentation

- Reference and architecture diagram ([#410](https://github.com/chrjabs/rustsat/pull/410)) ([ef9aab2](ef9aab2f0c5fc35c288e59f35619706c331cab2b))
- Fix reference doi and pages ([#442](https://github.com/chrjabs/rustsat/pull/442)) ([3a352f9](3a352f9869781c6848aaccbc1736fbfd33f06117))

### Features

- Incremental solver simulator ([43746cf](43746cf8d1decf7810d74df7189f584f859cc7eb)), fixes #15

### Miscellaneous Tasks

- Clippy ([d959a33](d959a3366380a48b9ca00a4ede6b386f26f8dd25))
- Update patch updates ([#412](https://github.com/chrjabs/rustsat/pull/412)) ([9a9621d](9a9621ddde4d9d7c235f1dfcb98ac06e977a315d)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate syn to v2.0.104 ([#413](https://github.com/chrjabs/rustsat/pull/413)) ([b61bd30](b61bd3037f275a0e71f0912a5312f13fea55662a)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>
- Update rust crate minijinja to 2.11.0 ([#417](https://github.com/chrjabs/rustsat/pull/417)) ([435c787](435c7879921aa7ea51d4943e11b09db9ff460613)), Co-authored-by:renovate[bot] <29139614+renovate[bot]@users.noreply.github.com>

<!-- generated by git-cliff -->
## [0.7.2] - 2025-05-30

### Bug Fixes

- Always cache node values in `ValueIter` (#374)

### Documentation

- Citation instructions (#394)

### Features

- `IntoIterator` for `&Assignment` (#397)

### Miscellaneous Tasks

- Nightly development toolchain (#372)
- Format `Cargo.toml` (#386)
- Update PyO3 (#393)

<!-- generated by git-cliff -->
## [0.7.1] - 2025-05-01

### Bug Fixes

- GTE bug with limited connections (#357)
- Safe deserialization for `Var`

### Documentation

- Update badges and docs link (#366)

### Miscellaneous Tasks

- Update patch updates (#349)
- Update patch updates (#361)
- Update patch updates (#363)
- Update rust crate syn to v2.0.101 (#364)
- Codegen tool for generating bindings
- Migrate to mainly self-hosted runners
- Update rust version
- Slightly clean up dependencies

### Testing

- C-API tests with custom harness

<!-- generated by git-cliff -->
## [0.7.0] - 2025-04-03

All `rustsat-` crates now follow the version number of the main crate.

### Bug Fixes

- `ReindexingVarManager` map with identity with initialized with next free

### Documentation

- Copy past typos in encoding traits
- Document crates and features
- Update shield style

### Features

- Add `Debug` implementations for everything
- `pigeons` VeriPB library
- Implement `pigeons` traits for types
- [**breaking**] More functionality on constraint types
- Reified cardinality/PB encodings in `atomics`
- `Initialize` trait
- `len` and `is_empty` for `Assignment`
- Certified encoding traits
- Implement certified encoding traits for simulators
- Certified `Totalizer` and `GeneralizedTotalizer`
- Default certified constraint encoders
- Lower bounding traits for referencing DB totalizers
- Lower bounding totalizers
- [**breaking**] `Monotone` trait for encodings

### Miscellaneous Tasks

- Code spell-checking
- Bump MSRV to `1.75.0`
- Remove all elements deprecated in 0.6.0 and before

### Performance

- [**breaking**] Remove blanket implementations for both bounding encodings

### Refactor

- [**breaking**] Move totalizer database to separate module
- [**breaking**] Don't use `anyhow` in encoding API
- [**breaking**] Remove non-db totalizer encodings

### Testing

- Lower-bounding tests for `DbTotalizer`

<!-- generated by git-cliff -->
## [0.6.6] - 2025-03-27

### Bug Fixes

- Two bugs in `BinaryAdder`
- Don't attempt scraping examples that rely on cyclic dependencies

### Features

- Optimize `DbGte` building code

### Miscellaneous Tasks

- Fix warnings in benches

### Testing

- Extend pb-enc benchmarks

<!-- generated by git-cliff -->
## [0.6.5] - 2025-03-25

### Features

- SIS MaxSAT algorithm
- Add examples from `rustsat-tools`
- Main branch documentation available [here](https://christophjabs.info/rustsat/main/rustsat)
- Expose literal parsing functions as internals

### Bug Fixes

- Use var count from DIMACS header as minimum

### Documentation

- Document MSRV policy

### Testing

- Basic tests for am1 encodings

### Miscellaneous Tasks

- Cargo fmt
- Cargo clippy
- Update rust crate syn to v2.0.100 (#298)
- Update patch updates (#288)
- Update patch updates (#291)
- Update patch updates (#304)
- Update PyO3 to 0.24.0
- Force synced versions via workspace
- Bump MSRV to 1.74.0
- Temporarily disable semver-checks lint
- Remove deprecated CI badges

<!-- generated by git-cliff -->
## [0.6.4] - 2025-02-18

### Features

- Optional serde support behind `serde` feature

### Bug Fixes

- Dpw reserve don't build unnecessary structure

### Dependencies

- Update patch updates (#219)
- Update rust crate quote to v1.0.38 (#222)
- Update patch updates (#241)
- Update rust crate syn to v2.0.98 (#259)

<!-- generated by git-cliff -->
## [0.6.3] - 2024-12-20

### Miscellaneous Tasks

- Exclude unnecessary files from release

<!-- generated by git-cliff -->
## [0.6.2] - 2024-12-13

### Features

- Check variable addition overflow in debug
- `Var` and `Lit` constructors in `const` context
- Implement `kani::Arbitrary` for `TernaryVal`
- `BinaryAdder` PB encoding
- Initialize encodings when calling `reserve`
- Include rustsat version in header
- Include C sources for newest version

### Bug Fixes

- Unnecessary `mut` warning in `clause![]`

### Documentation

- Spelling

### Testing

- Switch to nextest for running tests

### Miscellaneous Tasks

- Bump a bunch of dependencies
- Cleanup file endings and trailing whitespace
- Set up pre-commit hooks
- Group dependabot PRs
- Clippy
- Do not run nextest if no tests

<!-- generated by git-cliff -->
## [0.6.1] - 2024-10-16

### Documentation

- Fix docsrs build

<!-- generated by git-cliff -->
## [0.6.0] - 2024-10-16

### Features

- External solver interface
- Batsat solver interface
- Generalize batsat interface
- `lit` method for `Var`
- Implement `Default` for `TernaryVal`
- `iter` method for `Assignment`
- `is_sat` for `Cnf` and `Assignment` ergonomics
- `Propagate` trait
- `Cl` as light-weight DST for clauses
- [**breaking**] Add `evaluate`, replacing `is_sat`
- Add generalized totalizer to capi
- `Cnf::clear`
- Ladder at-most-one encoding
- Bitwise at-most-one encoding
- Commander at-most-one encoding
- Bimander at-most-one encoding

### Documentation

- Fix ambiguous links
- Mark `internals` properly
- Fix typos

### Miscellaneous Tasks

- Move main crate to project root
- Pedantic clippy
- [**breaking**] Breaking clippy suggestions
- [**breaking**] Rename constraint types
- Update dependencies
- Run clippy nightly on prs
- Update dependencies
- Clippy with most-recent nightly
- Set up nix dev shell and tools package

### Refactor

- [**breaking**] Make reading functions take reader by reference
- Use bindgen to generate solver bindings

### Testing

- Paths relative to manifest
- Basic kani harnesses for `Var` and `Lit`

### Api

- [**breaking**] Mark unchecked functions as unsafe

<!-- generated by git-cliff -->
## [0.5.1] - 2024-06-12

### Features

- Incremental precision in DPW
- Format vars and lits nicely with debug

### Bug Fixes

- Make `Node` type (of `dbtotalizer`) opaque. This is technically a breaking
  change, but since the `Node` type was never intended to be transparent, we are
  _not_ treating it as one. If you are relying on having access to the `Node`
  type, use the feature `internal` instead, but note that the internal API is
  unstable.

### Testing

- Fix warnings

<!-- generated by git-cliff -->
## [0.5.0] - 2024-04-30

This release contains breaking changes. For detailed instructions on how to
handle migration, please refer to the [migration
guide](https://github.com/chrjabs/rustsat/blob/main/docs/0-5-0-migration-guide.md).

### Bug Fixes

- Incorrect coarse_ub in dpw when unweighted
- Dynamic polynomial watchdog edge cases with < 2 inputs

### Documentation

- Clarify lit rep and relation to IPASIR/DIMACS
- Add missing documentation
- Fix broken links

### Features

- Migrate error handling to `anyhow` create
- Move IPASIR bindings to separate crate
- Instance ergonomics for member variables
- Ergonomics for opb writing
- Ergonomics for dimacs writing
- Add `add_clause_ref` method to `Solve` trait
- Add `add_nary` function
- Have file parsers take `BufRead` types
- `Extend<&Clause>` for solvers
- Catch memory out in solvers
- Catch memory outs in clause collector
- Parse external solver output
- `ipasir-display` feature

### Miscellaneous Tasks

- Update to `pyo3` 0.21
- Specify minimum rust version

### Performance

- Add `BufWriter` when writing to file
- Avoid unnecessary cloning

### Refactor

- Clean up control flow in solver methods
- Clean up control flow in dimacs parsing
- Factor out C-API
- Factor out Python API

<!-- generated by git-cliff -->
## [0.4.3] - 2024-02-22

### Features

- Internal `from_raw` methods for db totalizers
- Thorough merge strategy for `NodeById`
- Make opb defaults more like pbo competition specs
- Output opbs with `#variable` line

### Bug Fixes

- Remove `weight_sum` field from `DbGte`

### Documentation

- Disable cbindgen on docs.rs

<!-- generated by git-cliff -->
<!-- generated by git-cliff -->
## [0.4.2] - 2024-01-11

### Documentation

- Mark required features in documentation on [docs.rs](https://docs.rs/rustsat)

## [0.4.1] - 2024-01-11

### Documentation

- Improve doc examples
- Add shields to READMEs

### Features

- Helpful shortcuts in instances and solver
- Index assignments by var and negate ternary vals

<!-- generated by git-cliff -->
## [0.4.0] - 2023-12-18

### Bug Fixes

- Set var manager in SatInstance::from_iter
- Set vm correctly in SatInstance::from(Cnf)
- Coarse convergence bounds
- Link capi tests to archive libs
- Typo in capi
- Parse empty instances correctly
- Limited connections in node db
- Next value in db-referencing gtes

### Documentation

- (limited) python api documentation

### Features

- Python api expose lit, clause, cnf
- Python len and indexing support for clause and cnf
- Feature switch for python api
- Python iterators
- Totalizer and comparison operators in pyapi
- Expose all encodings in python api
- Extend internal node api
- Limited connections in node db
- Constant method for objective
- Allow cloning totalizer db

## [0.3.0]

### Refactor

- Allow encodings to output straight to solvers

### Features

- Alternative totalizer implementation based on a totalizer database
- Dynamic polynomial watchdog encoing
- Changes to public API: changed some vectors to slices
- Changed internal variable/literal representation from `usize` to `u32`

## [0.2.x]

Solver interfaces factored out into separate crates.
See detailed changes in [GitHub Releases](https://github.com/chrjabs/rustsat/releases).

## [0.1.2]

Updated initial version with working dependencies.

## [0.1.0] and [0.1.1]

Yanked because of dependencies that don't exist anymore
